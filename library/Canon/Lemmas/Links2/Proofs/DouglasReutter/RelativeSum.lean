import Canon.Lemmas.Links2.Proofs.DouglasReutter.ChosenRepresentatives
import Canon.Lemmas.Links2.Proofs.DouglasReutter.SimplexWeight
import Canon.Published2.DouglasReutter.RelativeStateSum

/-!
# The state sum of a complex relative to a subcomplex

In the proof that the state sum of Douglas and Reutter is local, a set of simplices has a state sum
for fixed labels outside: the sum over the labels of its edges, triangles and tetrahedra of the
product of the weights of its simplices.  Let these be the simplices of a complex `K` outside a
subcomplex `L` that contains its boundary.  Then this is the official state sum
`Published2.DouglasReutter.relativeStateSum` of `K`.

## Main results

* `Published2.Links.LocalStateSum.complexSum_eq_relativeStateSum`: the two state sums agree.
-/

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex
open DouglasReutter DouglasReutter.Locality
open Published2.DouglasReutter (OrdSimplex posBasis dualVector orderSign Representatives
  IsBoundaryPair relativeStateSum restrict glue glue_of_mem glue_of_notMem)

universe w' w v u u₁

namespace Published2.Links.LocalStateSum

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  {M : SemistrictMonoidal B} {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] {ρ : Palette M}
  {V : Type u₁} [LinearOrder V] {K L : PreAbstractSimplicialComplex V} {Γ : State M K}

/-- The restriction of a state to a subcomplex belongs to the same palette. -/
theorem UsesPalette.restrict (hΓ : UsesPalette Γ ρ) (hL : L ≤ K) :
    UsesPalette (restrict Γ hL) ρ :=
  ⟨fun _ => hΓ.obj _, fun t => hΓ.hom ⟨t.1, t.2.1, t.2.2.1, hL t.2.2.2⟩⟩

section Labelling

variable {hΓ : UsesPalette Γ ρ} {c : ∀ κ, Fin (Module.finrank k (Γ.AssocSpace true κ))}
  {f : Finset V → Label ρ k}

/-- The labels of a state are those of its restriction to a subcomplex. -/
theorem IsLabelling.restrict (hf : IsLabelling hΓ c f) (hL : L ≤ K) :
    IsLabelling (hΓ.restrict hL)
      (fun κ => c ⟨κ.1, κ.2.1, κ.2.2.1, κ.2.2.2.1, hL κ.2.2.2.2⟩) f :=
  ⟨fun e => hf.edge ⟨e.1, e.2.1, hL e.2.2⟩, fun t => hf.triangle ⟨t.1, t.2.1, t.2.2.1, hL t.2.2.2⟩,
    fun κ => hf.tetrahedron ⟨κ.1, κ.2.1, κ.2.2.1, κ.2.2.2.1, hL κ.2.2.2.2⟩⟩

/-- The labels of the edges and triangles determine the state. -/
theorem state_ext {Γ' : State M K} (hΓ : UsesPalette Γ ρ) (hΓ' : UsesPalette Γ' ρ)
    (he : ∀ e, (⟨Γ.obj e, hΓ.obj e⟩ : ρ.obj) = ⟨Γ'.obj e, hΓ'.obj e⟩)
    (ht : ∀ t, (Label.ofTri ⟨Γ.hom t, hΓ.hom t⟩ : Label ρ k) = .ofTri ⟨Γ'.hom t, hΓ'.hom t⟩) :
    Γ = Γ' := by
  obtain ⟨o, m, hs, hs'⟩ := Γ
  obtain ⟨o', m', hs₂, hs₂'⟩ := Γ'
  obtain rfl : o = o' := funext fun e => congrArg Subtype.val (he e)
  obtain rfl : m = m' := funext fun t => by simpa using ht t
  rfl

/-- The label of a tetrahedron determines the number of the basis vector. -/
theorem IsLabelling.index_eq {c' : ∀ κ, Fin (Module.finrank k (Γ.AssocSpace true κ))}
    {f' : Finset V → Label ρ k} (hf : IsLabelling hΓ c f) (hf' : IsLabelling hΓ c' f')
    {κ : K.OrdTetrahedron} (hκ : f (OrdSimplex.tetrahedron κ).support =
      f' (OrdSimplex.tetrahedron κ).support) : c κ = c' κ := by
  rw [hf.tetrahedron, hf'.tetrahedron] at hκ
  simp only [Sum.inr.injEq] at hκ
  exact sigma_mk_injective
    (β := fun τ : TetLabel ρ => Fin (Module.finrank k (τ.left ⟶ τ.right))) hκ

/-- The labels determine the state and the numbers of the basis vectors. -/
theorem IsLabelling.injective {Γ' : State M K} {hΓ' : UsesPalette Γ' ρ}
    {c' : ∀ κ, Fin (Module.finrank k (Γ'.AssocSpace true κ))} (hf : IsLabelling hΓ c f)
    (hf' : IsLabelling hΓ' c' f) : Γ = Γ' ∧ c ≍ c' := by
  obtain rfl := state_ext hΓ hΓ' (fun e => Sum.inl.inj ((hf.edge e).symm.trans (hf'.edge e)))
    fun t => (hf.triangle t).symm.trans (hf'.triangle t)
  exact ⟨rfl, heq_of_eq (funext fun κ => hf.index_eq hf' rfl)⟩

/-- Two labellings for one state and the same numbers agree on the simplices that carry labels. -/
theorem IsLabelling.eq_of_mem {f' : Finset V → Label ρ k} (hf : IsLabelling hΓ c f)
    (hf' : IsLabelling hΓ c f') {s : Finset V} (hs : s ∈ K.faces) (h2 : 2 ≤ s.card)
    (h4 : s.card ≤ 4) : f s = f' s := by
  obtain ⟨t, rfl⟩ := OrdSimplex.exists_support_eq hs (h4.trans (by norm_num))
  cases t with
  | vertex v =>
    rw [OrdSimplex.support, Finset.card_singleton] at h2
    omega
  | edge e => exact (hf.edge e).trans (hf'.edge e).symm
  | triangle t => exact (hf.triangle t).trans (hf'.triangle t).symm
  | tetrahedron κ => exact (hf.tetrahedron κ).trans (hf'.tetrahedron κ).symm
  | fourSimplex ξ =>
    rw [Published2.DouglasReutter.card_support_fourSimplex] at h4
    omega

/-- Every state has labels. -/
theorem exists_isLabelling (hΓ : UsesPalette Γ ρ)
    (c : ∀ κ, Fin (Module.finrank k (Γ.AssocSpace true κ))) (f₀ : Finset V → Label ρ k) :
    ∃ f, IsLabelling hΓ c f := by
  let l (s : OrdSimplex K) : Label ρ k := match s with
    | .edge e => .inl ⟨Γ.obj e, hΓ.obj e⟩
    | .triangle t => .ofTri ⟨Γ.hom t, hΓ.hom t⟩
    | .tetrahedron κ => .ofTet (tetLabel hΓ κ) (c κ)
    | _ => f₀ ∅
  have hl (s : OrdSimplex K) : Function.extend OrdSimplex.support l f₀ s.support = l s :=
    OrdSimplex.support_injective.extend_apply l f₀ s
  exact ⟨_, fun e => hl (.edge e), fun t => hl (.triangle t), fun κ => hl (.tetrahedron κ)⟩

end Labelling

variable {R : Choice ρ V} {ω : Representatives M V}

/-- A state with chosen labels belongs to the palette. -/
theorem usesPalette_of_contains (hω : IsChoiceOf R ω) (hΓ : ω.Contains Γ) : UsesPalette Γ ρ :=
  ⟨fun e => R.obj_subset _ (((contains_iff hω).1 hΓ).1 e),
    fun t => R.hom_subset _ _ _ _ (((contains_iff hω).1 hΓ).2 t)⟩

/-- Finitely many states of a finite complex have chosen labels. -/
theorem finite_contains [Finite K.faces] (hω : IsChoiceOf R ω) :
    Finite {Γ : State M K // ω.Contains Γ} := by
  have : Finite K.OrdEdge := .of_injective (OrdSimplex.edge (K := K)) fun _ _ => by simp
  have : Finite K.OrdTriangle := .of_injective (OrdSimplex.triangle (K := K)) fun _ _ => by simp
  have := ρ.finite_obj.to_subtype
  have := fun A X Y => (ρ.finite_hom A X Y).to_subtype
  have hU (Γ : {Γ : State M K // ω.Contains Γ}) := usesPalette_of_contains hω Γ.2
  refine Finite.of_injective (β := Σ o : K.OrdEdge → ρ.obj,
    ∀ t : K.OrdTriangle, ρ.hom (o t.edge2).1 (o t.edge0).1 (o t.edge1).1)
    (fun Γ => ⟨fun e => ⟨Γ.1.obj e, (hU Γ).obj e⟩, fun t => ⟨Γ.1.hom t, (hU Γ).hom t⟩⟩) ?_
  rintro ⟨⟨o₁, m₁, s₁, s₁'⟩, i₁⟩ ⟨⟨o₂, m₂, s₂, s₂'⟩, i₂⟩ he
  simp only [Sigma.mk.injEq] at he
  obtain rfl : o₁ = o₂ := funext fun a => congrArg Subtype.val (congrFun he.1 a)
  obtain rfl : m₁ = m₂ := funext fun t => congrArg Subtype.val (congrFun (eq_of_heq he.2) t)
  rfl

/-- The simplices outside a subcomplex that carry labels. -/
theorem mem_labelled_iff {D : Finset (Finset V)} (hD : ∀ s, s ∈ D ↔ s ∈ K.faces ∧ s ∉ L.faces)
    (s : OrdSimplex K) (h2 : 2 ≤ s.support.card) (h4 : s.support.card ≤ 4) :
    s.support ∈ labelled D ↔ s.support ∉ L.faces :=
  ⟨fun hs => ((hD _).1 (Finset.mem_filter.1 hs).1).2,
    fun hs => Finset.mem_filter.2 ⟨(hD _).2 ⟨s.support_mem, hs⟩, h2, h4⟩⟩

section Boundary

variable {D : Finset (Finset V)} {Γ₀ : State M L} {hΓ₀ : UsesPalette Γ₀ ρ}
  {c₀ : ∀ κ, Fin (Module.finrank k (Γ₀.AssocSpace true κ))} {f₀ : Finset V → Label ρ k}

/-- Labels of a state on a subcomplex extend to labels of a state of the complex that restricts to
it, with any numbers at the other tetrahedra. -/
theorem exists_isLabelling_extending (hL : L ≤ K) (hD : ∀ s, s ∈ D ↔ s ∈ K.faces ∧ s ∉ L.faces)
    (hf₀ : IsLabelling hΓ₀ c₀ f₀) (hΓ : UsesPalette Γ ρ) (hr : restrict Γ hL = Γ₀)
    (c : ∀ κ : {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ L.faces},
      Fin (Module.finrank k (Γ.AssocSpace true κ.1))) :
    ∃ f c', IsLabelling hΓ c' f ∧ (∀ κ, c' κ.1 = c κ) ∧ ∀ s ∉ labelled D, f s = f₀ s := by
  classical
  subst hr
  let c' (κ : K.OrdTetrahedron) : Fin (Module.finrank k (Γ.AssocSpace true κ)) :=
    if hκ : (OrdSimplex.tetrahedron κ).support ∈ L.faces then
      c₀ ⟨κ.1, κ.2.1, κ.2.2.1, κ.2.2.2.1, hκ⟩ else c ⟨κ, hκ⟩
  obtain ⟨f, hf⟩ := exists_isLabelling hΓ c' f₀
  refine ⟨fun s => if s ∈ labelled D then f s else f₀ s, c',
    ⟨fun e => ?_, fun t => ?_, fun κ => ?_⟩, fun κ => dif_neg κ.2, fun s hs => if_neg hs⟩
  · have hm := mem_labelled_iff hD (.edge e) (Finset.card_pair e.2.1.ne).ge
      ((Finset.card_pair e.2.1.ne).trans_le (by norm_num))
    by_cases he : (OrdSimplex.edge e).support ∈ L.faces
    · exact (if_neg fun h => hm.1 h he).trans (hf₀.edge ⟨e.1, e.2.1, he⟩)
    · exact (if_pos (hm.2 he)).trans (hf.edge e)
  · have hm := mem_labelled_iff hD (.triangle t) (by rw [card_support_triangle]; norm_num)
      (by rw [card_support_triangle]; norm_num)
    by_cases ht : (OrdSimplex.triangle t).support ∈ L.faces
    · exact (if_neg fun h => hm.1 h ht).trans (hf₀.triangle ⟨t.1, t.2.1, t.2.2.1, ht⟩)
    · exact (if_pos (hm.2 ht)).trans (hf.triangle t)
  · have hc := Published2.DouglasReutter.card_support_tetrahedron κ
    have hm := mem_labelled_iff hD (.tetrahedron κ) (by rw [hc]; norm_num) hc.le
    by_cases hκ : (OrdSimplex.tetrahedron κ).support ∈ L.faces
    · have hc' : c' κ = c₀ ⟨κ.1, κ.2.1, κ.2.2.1, κ.2.2.2.1, hκ⟩ := dif_pos hκ
      exact (if_neg fun h => hm.1 h hκ).trans
        ((hf₀.tetrahedron ⟨κ.1, κ.2.1, κ.2.2.1, κ.2.2.2.1, hκ⟩).trans
          (congrArg (Label.ofTet (tetLabel hΓ κ)) hc'.symm))
    · exact (if_pos (hm.2 hκ)).trans (hf.tetrahedron κ)

/-- At a tetrahedron of the subcomplex the number of the basis vector is that of the boundary. -/
theorem index_eq {hL : L ≤ K} {hΓ : UsesPalette Γ ρ} {hΓ₀ : UsesPalette (restrict Γ hL) ρ}
    {c₀ : ∀ κ, Fin (Module.finrank k ((restrict Γ hL).AssocSpace true κ))}
    (hD : ∀ s, s ∈ D ↔ s ∈ K.faces ∧ s ∉ L.faces) (hf₀ : IsLabelling hΓ₀ c₀ f₀)
    {c : ∀ κ, Fin (Module.finrank k (Γ.AssocSpace true κ))} {f : Finset V → Label ρ k}
    (hf : IsLabelling hΓ c f) (hff₀ : ∀ s ∉ labelled D, f s = f₀ s) {κ : K.OrdTetrahedron}
    (hκ : (OrdSimplex.tetrahedron κ).support ∈ L.faces) :
    c κ = c₀ ⟨κ.1, κ.2.1, κ.2.2.1, κ.2.2.2.1, hκ⟩ := by
  have hn := hff₀ _ fun h => ((hD _).1 (Finset.mem_filter.1 h).1).2 hκ
  exact (hf.restrict hL).index_eq (κ := ⟨κ.1, κ.2.1, κ.2.2.1, κ.2.2.2.1, hκ⟩) hf₀ hn

variable (h : M.IsPrefusion k)

/-- The chosen basis vectors are glued from those of the subcomplex and the others. -/
theorem posBasis_eq_glue (hL : L ≤ K) (hD : ∀ s, s ∈ D ↔ s ∈ K.faces ∧ s ∉ L.faces)
    (hf₀ : IsLabelling hΓ₀ c₀ f₀) {hΓ : UsesPalette Γ ρ} (hr : restrict Γ hL = Γ₀)
    {c : ∀ κ, Fin (Module.finrank k (Γ.AssocSpace true κ))} {f : Finset V → Label ρ k}
    (hf : IsLabelling hΓ c f) (hff₀ : ∀ s ∉ labelled D, f s = f₀ s) :
    (fun κ => posBasis h Γ κ (c κ)) =
      glue hL (hr.symm ▸ fun κ => posBasis h Γ₀ κ (c₀ κ)) fun κ => posBasis h Γ κ.1 (c κ.1) := by
  subst hr
  funext κ
  by_cases hκ : (OrdSimplex.tetrahedron κ).support ∈ L.faces
  · rw [index_eq hD hf₀ hf hff₀ hκ]
    exact (glue_of_mem (fun κ => posBasis h (restrict Γ hL) κ (c₀ κ))
      (fun κ => posBasis h Γ κ.1 (c κ.1)) hκ).symm
  · exact (glue_of_notMem (fun κ => posBasis h (restrict Γ hL) κ (c₀ κ))
      (fun κ => posBasis h Γ κ.1 (c κ.1)) hκ).symm

/-- The dual vectors are glued from those of the subcomplex and the others. -/
theorem dualVector_eq_glue [IsAlgClosed k] {P : M.PlanarPivotal} (S : Pivotal P) (hL : L ≤ K)
    (hD : ∀ s, s ∈ D ↔ s ∈ K.faces ∧ s ∉ L.faces)
    (hf₀ : IsLabelling hΓ₀ c₀ f₀) {hΓ : UsesPalette Γ ρ} (hr : restrict Γ hL = Γ₀)
    {c : ∀ κ, Fin (Module.finrank k (Γ.AssocSpace true κ))} {f : Finset V → Label ρ k}
    (hf : IsLabelling hΓ c f) (hff₀ : ∀ s ∉ labelled D, f s = f₀ s) :
    (fun κ => dualVector h S Γ κ (c κ)) =
      glue hL (hr.symm ▸ fun κ => dualVector h S Γ₀ κ (c₀ κ))
        fun κ => dualVector h S Γ κ.1 (c κ.1) := by
  subst hr
  funext κ
  by_cases hκ : (OrdSimplex.tetrahedron κ).support ∈ L.faces
  · rw [index_eq hD hf₀ hf hff₀ hκ]
    exact (glue_of_mem (fun κ => dualVector h S (restrict Γ hL) κ (c₀ κ))
      (fun κ => dualVector h S Γ κ.1 (c κ.1)) hκ).symm
  · exact (glue_of_notMem (fun κ => dualVector h S (restrict Γ hL) κ (c₀ κ))
      (fun κ => dualVector h S Γ κ.1 (c κ.1)) hκ).symm

end Boundary

variable [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  (oK : K.realization.Orientation 4) {σ : Finset V → ℤˣ} {D : Finset (Finset V)}

/-- The weight of the labels of a state is the product of its official weights. -/
theorem prod_weight_eq [Finite K.faces] (hD : ∀ s, s ∈ D ↔ s ∈ K.faces ∧ s ∉ L.faces)
    (hσ : ∀ ξ : K.OrdFourSimplex, σ (OrdSimplex.fourSimplex ξ).support = 1 ↔ orderSign oK ξ = 1)
    (hω : IsChoiceOf R ω) (hΓω : ω.Contains Γ) {hΓ : UsesPalette Γ ρ}
    {c : ∀ κ, Fin (Module.finrank k (Γ.AssocSpace true κ))} {f : Finset V → Label ρ k}
    (hf : IsLabelling hΓ c f) :
    ∏ s ∈ D, weight h S R σ f s = ∏ᶠ s : {s : OrdSimplex K // s.support ∉ L.faces},
      Published2.DouglasReutter.weight h S oK Γ (fun κ => posBasis h Γ κ (c κ))
        (fun κ => dualVector h S Γ κ (c κ)) s.1 := by
  classical
  have := Fintype.ofFinite {s : OrdSimplex K // s.support ∉ L.faces}
  obtain ⟨hobj, hhom⟩ := (contains_iff hω).1 hΓω
  rw [finprod_eq_prod_of_fintype]
  simp only [← weight_support h S oK hf hobj hhom hσ]
  rw [← Finset.prod_image (s := Finset.univ) (f := weight h S R σ f)
    (g := fun s : {s : OrdSimplex K // s.support ∉ L.faces} => s.1.support) fun s _ t _ hst =>
      Subtype.ext (OrdSimplex.support_injective hst)]
  refine (Finset.prod_subset (fun s hs => ?_) fun s hs hs' => ?_).symm
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hs
    exact (hD _).2 ⟨t.1.support_mem, t.2⟩
  · have h5 : 5 < s.card := by
      by_contra h5
      obtain ⟨t, rfl⟩ := OrdSimplex.exists_support_eq ((hD _).1 hs).1 (not_lt.1 h5)
      exact hs' (Finset.mem_image.2 ⟨⟨t, ((hD _).1 hs).2⟩, Finset.mem_univ _, rfl⟩)
    rw [weight, if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_neg (by omega)]

/-- Labels of weight different from zero that extend those of a state on a subcomplex are the labels
of a state that restricts to it. -/
theorem exists_state_of_weight_ne_zero (hL : L ≤ K)
    (hD : ∀ s, s ∈ D ↔ s ∈ K.faces ∧ s ∉ L.faces) (hω : IsChoiceOf R ω) {Γ₀ : State M L}
    {hΓ₀ : UsesPalette Γ₀ ρ} {c₀ : ∀ κ, Fin (Module.finrank k (Γ₀.AssocSpace true κ))}
    {f₀ : Finset V → Label ρ k} (hf₀ : IsLabelling hΓ₀ c₀ f₀) (hΓ₀ω : ω.Contains Γ₀)
    {f : Finset V → Label ρ k} (hff₀ : ∀ s ∉ labelled D, f s = f₀ s)
    (hf : ∀ s ∈ D, weight h S R σ f s ≠ 0) :
    ∃ (Γ : State M K) (hΓ : UsesPalette Γ ρ)
      (c : ∀ κ, Fin (Module.finrank k (Γ.AssocSpace true κ))),
      ω.Contains Γ ∧ restrict Γ hL = Γ₀ ∧ IsLabelling hΓ c f := by
  classical
  obtain ⟨hobj₀, hhom₀⟩ := (contains_iff hω).1 hΓ₀ω
  have hL' (s : Finset V) (hs : s ∈ L.faces) : f s = f₀ s :=
    hff₀ s fun h => ((hD s).1 (Finset.mem_filter.1 h).1).2 hs
  have hedge (e : K.OrdEdge) : ∃ a : ρ.obj, f (OrdSimplex.edge e).support = .inl a ∧
      a.1 ∈ R.obj (OrdSimplex.edge e).support := by
    by_cases he : (OrdSimplex.edge e).support ∈ L.faces
    · exact ⟨_, (hL' _ he).trans (hf₀.edge ⟨e.1, e.2.1, he⟩), hobj₀ ⟨e.1, e.2.1, he⟩⟩
    · have := hf _ ((hD _).2 ⟨OrdSimplex.support_mem (.edge e), he⟩)
      have hc : (OrdSimplex.edge e).support.card = 2 := Finset.card_pair e.2.1.ne
      rw [weight, if_neg (by omega), if_pos hc] at this
      rcases hl : f (OrdSimplex.edge e).support with a | _ | _
      · exact ⟨a, rfl, mem_of_edgeWeight_ne_zero h S this (by rw [hl]; rfl)⟩
      all_goals exact absurd (by rw [hl]; rfl) this
  choose o ho hoR using hedge
  have htri (t : K.OrdTriangle) : ∃ m : ρ.hom (o t.edge2).1 (o t.edge0).1 (o t.edge1).1,
      f (OrdSimplex.triangle t).support = .ofTri m ∧
        m.1 ∈ R.hom (OrdSimplex.triangle t).support _ _ _ := by
    by_cases ht : (OrdSimplex.triangle t).support ∈ L.faces
    · let t' : L.OrdTriangle := ⟨t.1, t.2.1, t.2.2.1, ht⟩
      have h2 := Sum.inl.inj ((ho t.edge2).symm.trans
        ((hL' _ (OrdSimplex.support_mem (.edge t'.edge2))).trans (hf₀.edge t'.edge2)))
      have h0 := Sum.inl.inj ((ho t.edge0).symm.trans
        ((hL' _ (OrdSimplex.support_mem (.edge t'.edge0))).trans (hf₀.edge t'.edge0)))
      have h1 := Sum.inl.inj ((ho t.edge1).symm.trans
        ((hL' _ (OrdSimplex.support_mem (.edge t'.edge1))).trans (hf₀.edge t'.edge1)))
      rw [h2, h0, h1]
      exact ⟨_, (hL' _ ht).trans (hf₀.triangle t'), hhom₀ t'⟩
    · have := hf _ ((hD _).2 ⟨OrdSimplex.support_mem (.triangle t), ht⟩)
      have hc := card_support_triangle t
      rw [weight, if_neg (by omega), if_neg (by omega), dif_pos hc] at this
      simp only [orderEmbOfFin_eq (strictMono_triangle t) (support_triangle t)] at this
      rcases hl : f (OrdSimplex.triangle t).support with _ | ⟨A, X, Y, g⟩ | _
      · exact absurd (by rw [hl]; rfl) this
      · rw [hl] at this
        obtain ⟨hA, hX, hY, hg⟩ := (ite_ne_right_iff.1 this).1
        have hA : IsObj (f (OrdSimplex.edge t.edge2).support) A := hA
        have hX : IsObj (f (OrdSimplex.edge t.edge0).support) X := hX
        have hY : IsObj (f (OrdSimplex.edge t.edge1).support) Y := hY
        rw [ho] at hA hX hY
        obtain rfl : (o t.edge2).1 = A := hA
        obtain rfl : (o t.edge0).1 = X := hX
        obtain rfl : (o t.edge1).1 = Y := hY
        exact ⟨g, rfl, hg⟩
      · exact absurd (by rw [hl]; rfl) this
  choose m hm hmR using htri
  let Γ : State M K := ⟨fun e => (o e).1, fun t => (m t).1, fun e => ρ.isSimple_of_mem (o e).2,
    fun t => ρ.simple_of_mem (m t).2⟩
  have hΓ : UsesPalette Γ ρ := ⟨fun e => (o e).2, fun t => (m t).2⟩
  have hr : restrict Γ hL = Γ₀ := state_ext (hΓ.restrict hL) hΓ₀
    (fun e => Sum.inl.inj ((ho ⟨e.1, e.2.1, hL e.2.2⟩).symm.trans
      ((hL' _ e.2.2).trans (hf₀.edge e))))
    fun t => (hm ⟨t.1, t.2.1, t.2.2.1, hL t.2.2.2⟩).symm.trans
      ((hL' _ t.2.2.2).trans (hf₀.triangle t))
  have htet (κ : K.OrdTetrahedron) : ∃ c : Fin (Module.finrank k (Γ.AssocSpace true κ)),
      f (OrdSimplex.tetrahedron κ).support = .ofTet (tetLabel hΓ κ) c := by
    by_cases hκ : (OrdSimplex.tetrahedron κ).support ∈ L.faces
    · subst hr
      exact ⟨_, (hL' _ hκ).trans (hf₀.tetrahedron ⟨κ.1, κ.2.1, κ.2.2.1, κ.2.2.2.1, hκ⟩)⟩
    · have := hf _ ((hD _).2 ⟨OrdSimplex.support_mem (.tetrahedron κ), hκ⟩)
      have hc := Published2.DouglasReutter.card_support_tetrahedron κ
      rw [weight, if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_pos hc] at this
      simp only [erase_tetrahedron κ rfl, hm] at this
      rcases hl : f (OrdSimplex.tetrahedron κ).support with _ | _ | ⟨τ, c⟩
      · exact absurd (by rw [hl]; rfl) this
      · exact absurd (by rw [hl]; rfl) this
      · rw [hl] at this
        obtain ⟨ha, hb, hc', hd⟩ := (ite_ne_right_iff.1 this).1
        obtain ⟨a, b, c', d, e, z, t1, t2, t3, t4⟩ := τ
        cases ha; cases hb; cases hc'; cases hd
        exact ⟨c, rfl⟩
  choose c hc using htet
  exact ⟨Γ, hΓ, c, (contains_iff hω).2 ⟨hoR, hmR⟩, hr, ho, hm, hc⟩

/-- **The two state sums with fixed labels on a subcomplex agree.** Let `L` be a subcomplex of a
finite oriented complex `K` that contains its boundary, with at most two 4-simplices on a
tetrahedron, and let `f₀` be the labels of a state `Γ₀` of `L` with the numbers `c₀` of basis
vectors at the tetrahedra.  Then the sum over the labels of the other simplices of `K`, with the
signs `σ` of the orientation and the labels in `R`, is the official state sum of `K` with boundary,
for the representatives `ω` that `R` consists of and for the vectors with the numbers `c₀` at the
tetrahedra of `L`. -/
theorem complexSum_eq_relativeStateSum (hK : IsBoundaryPair K L)
    (hD : ∀ s, s ∈ D ↔ s ∈ K.faces ∧ s ∉ L.faces)
    (hσ : ∀ ξ : K.OrdFourSimplex, σ (OrdSimplex.fourSimplex ξ).support = 1 ↔ orderSign oK ξ = 1)
    (hω : IsChoiceOf R ω) {Γ₀ : State M L} {hΓ₀ : UsesPalette Γ₀ ρ}
    {c₀ : ∀ κ, Fin (Module.finrank k (Γ₀.AssocSpace true κ))} {f₀ : Finset V → Label ρ k}
    (hf₀ : IsLabelling hΓ₀ c₀ f₀) (hΓ₀ω : ω.Contains Γ₀) :
    complexSum h S R σ D f₀ =
      relativeStateSum h S ω oK hK Γ₀ (fun κ => posBasis h Γ₀ κ (c₀ κ))
        (fun κ => dualVector h S Γ₀ κ (c₀ κ)) := by
  classical
  have := hK.finite.to_subtype
  have := finite_label (ω := ρ) (k := k)
  have : Finite K.OrdTetrahedron :=
    .of_injective (OrdSimplex.tetrahedron (K := K)) fun _ _ => by simp
  have := finite_contains (K := K) hω
  have : Finite {Γ : State M K // ω.Contains Γ ∧ restrict Γ hK.le = Γ₀} :=
    .of_injective (fun Γ => (⟨Γ.1, Γ.2.1⟩ : {Γ : State M K // ω.Contains Γ})) fun _ _ he =>
      Subtype.ext (Subtype.mk.inj he)
  let I := Σ Γ : {Γ : State M K // ω.Contains Γ ∧ restrict Γ hK.le = Γ₀},
    ∀ κ : {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ L.faces},
      Fin (Module.finrank k (Γ.1.AssocSpace true κ.1))
  have hU (i : I) : UsesPalette i.1.1 ρ := usesPalette_of_contains hω i.1.2.1
  choose F c hF hc hF₀ using fun i : I =>
    exists_isLabelling_extending hK.le hD hf₀ (hU i) i.1.2.2 i.2
  let ext (g : labelled D → Label ρ k) (s : Finset V) : Label ρ k :=
    if hs : s ∈ labelled D then g ⟨s, hs⟩ else f₀ s
  have hext₀ (g : labelled D → Label ρ k) (s) (hs : s ∉ labelled D) : ext g s = f₀ s := dif_neg hs
  have hext (i : I) : ext (fun s => F i s.1) = F i := funext fun s => by
    by_cases hs : s ∈ labelled D
    · exact dif_pos hs
    · exact (hext₀ (fun s => F i s.1) s hs).trans (hF₀ i s hs).symm
  -- labels without a state have weight zero
  have hzero (g : labelled D → Label ρ k) (hg : ∏ s ∈ D, weight h S R σ (ext g) s ≠ 0) :
      g ∈ Set.range fun (i : I) (s : labelled D) => F i s.1 := by
    obtain ⟨Γ, hΓ, d, hΓω, hr, hd⟩ := exists_state_of_weight_ne_zero h S hK.le hD hω hf₀ hΓ₀ω
      (hext₀ g) fun s hs h0 => hg (Finset.prod_eq_zero hs h0)
    let i : I := ⟨⟨Γ, hΓω, hr⟩, fun κ => d κ.1⟩
    have hci : c i = d := funext fun κ => by
      by_cases hκ : (OrdSimplex.tetrahedron κ).support ∈ L.faces
      · have hn : (OrdSimplex.tetrahedron κ).support ∉ labelled D := fun h =>
          ((hD _).1 (Finset.mem_filter.1 h).1).2 hκ
        exact (hF i).index_eq hd ((hF₀ i _ hn).trans (hext₀ g _ hn).symm)
      · exact hc i ⟨κ, hκ⟩
    refine ⟨i, funext fun ⟨s, hs⟩ => ?_⟩
    obtain ⟨hsD, h2, h4⟩ := Finset.mem_filter.1 hs
    exact ((hF i).eq_of_mem (hci ▸ hd) ((hD s).1 hsD).1 h2 h4).trans (dif_pos hs)
  have hinj : Function.Injective fun (i : I) (s : labelled D) => F i s.1 := fun i j hij => by
    have hFij : F i = F j := by rw [← hext i, ← hext j]; exact congrArg ext hij
    obtain ⟨h1, h2⟩ := (hF i).injective (hFij ▸ hF j)
    obtain ⟨⟨Γ, hΓ⟩, c₁⟩ := i
    obtain ⟨⟨Γ', hΓ'⟩, c₂⟩ := j
    obtain rfl : Γ = Γ' := h1
    exact congrArg (Sigma.mk _) (funext fun κ =>
      (hc _ κ).symm.trans ((congrFun (eq_of_heq h2) κ.1).trans (hc _ κ)))
  have := Fintype.ofFinite {Γ : State M K // ω.Contains Γ ∧ restrict Γ hK.le = Γ₀}
  have := fun Γ : {Γ : State M K // ω.Contains Γ ∧ restrict Γ hK.le = Γ₀} => Fintype.ofFinite
    (∀ κ : {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ L.faces},
      Fin (Module.finrank k (Γ.1.AssocSpace true κ.1)))
  have := Fintype.ofFinite (labelled D → Label ρ k)
  change ∑ᶠ g : labelled D → Label ρ k, ∏ s ∈ D, weight h S R σ (ext g) s = _
  rw [relativeStateSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp only [finsum_eq_sum_of_fintype]
  calc _ = ∑ i : I, ∏ s ∈ D, weight h S R σ (F i) s :=
        (Fintype.sum_of_injective _ hinj _ _ (fun g hg => not_ne_iff.1 fun hne => hg (hzero g hne))
          fun i => by rw [hext]).symm
    _ = ∑ Γ, ∑ d, ∏ s ∈ D, weight h S R σ (F ⟨Γ, d⟩) s :=
        Fintype.sum_sigma fun i : I => ∏ s ∈ D, weight h S R σ (F i) s
    _ = _ := Finset.sum_congr rfl fun Γ _ => Finset.sum_congr rfl fun d _ => by
        rw [prod_weight_eq h S oK hD hσ hω Γ.2.1 (hF ⟨Γ, d⟩),
          posBasis_eq_glue h hK.le hD hf₀ Γ.2.2 (hF ⟨Γ, d⟩) (hF₀ ⟨Γ, d⟩),
          dualVector_eq_glue h S hK.le hD hf₀ Γ.2.2 (hF ⟨Γ, d⟩) (hF₀ ⟨Γ, d⟩)]
        simp only [hc]

end Published2.Links.LocalStateSum
