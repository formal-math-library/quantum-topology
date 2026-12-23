import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.FinalOverFibre
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.Limits.RelativeLimitEdge
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.InfinityCat.Stable.FullInclusion

/-!
# Zero objects in simplicial sets of coCartesian sections

Let `q` be a coCartesian fibration over a quasicategory such that coCartesian edges that start
at a zero object of a fibre end at a zero object of a fibre.  A vertex that is zero in its fibre
is then both initial and final over `q`, so the family of these vertices extends to a section
over any map to the base; this section sends all edges to coCartesian edges and is a zero object
of every full simplicial set of sections that contains it (Lurie, *Higher algebra*, Proposition
1.1.4.4 for limits of stable infinity-categories, at the level of zero objects).

## Main results

* `InfinityCat.IsCoCartesianFibration.isInitialOver_of_isStronglyInitial_fibre`
* `InfinityCat.exists_isZeroVertex_fullSections`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S K : SSet.{u}} {q : X ⟶ S}

/-- A vertex is initial over a coCartesian fibration when the targets of the coCartesian edges
out of it are initial in their fibres. -/
theorem IsCoCartesianFibration.isInitialOver_of_isStronglyInitial_fibre [Quasicategory S]
    (hq : IsCoCartesianFibration q) {z : X _⦋0⦌}
    (hz : ∀ (z' : X _⦋0⦌) (e : Edge z z'), IsCoCartesianEdge q e.edge →
      ∃ (s : S _⦋0⦌) (w : (fibre q s : SSet.{u}) _⦋0⦌), IsStronglyInitial w ∧ w.1 = z') :
    IsInitialOver q z := by
  have := hq.1
  refine isInitialOver_of_isFibrewiseInitialOver (Y := S) (qY := 𝟙 S) (𝒴 := fun _ => True)
    (by simpa using hq.hasForwardTransport)
    (fun A K i _ a H g hH hg _ _ => ⟨H, Category.comp_id H, by simpa using hg.symm,
      by simpa using hH, fun _ => trivial⟩)
    (fun x => isCoCartesianEdge_σ hq.1 x) (fun _ _ => trivial) fun z' e he => ?_
  obtain ⟨s, w, hw, rfl⟩ := hz z' e he
  intro n σ τ hστ hfirst hτ
  have hs : q.app _ w.1 = s := (vertex_mem_fibre_iff q s w.1).1 w.2
  have hτ' : τ = SSet.const s := by simpa [hs] using hτ
  have hσ : σ ≫ q = SSet.const s := by rw [hστ, hτ', comp_const]
  let σ' : (∂Δ[n + 1] : SSet.{u}) ⟶ (fibre q s : SSet.{u}) :=
    Subcomplex.lift σ (range_le_fibre _ _ _ hσ)
  obtain ⟨l, hl⟩ := hw n σ' (Subtype.ext hfirst)
  refine ⟨l ≫ (fibre q s).ι, by rw [← Category.assoc, hl]; exact Subcomplex.lift_ι _ _, ?_⟩
  rw [Category.assoc, fibre_ι_comp, comp_const, hτ']

/-- The sections in a full simplicial subset are a full simplicial subset of all sections. -/
theorem isFullInclusion_fullSections (q : X ⟶ S) (u : K ⟶ S)
    (P : Set (((ihom K).obj X) _⦋0⦌)) :
    IsFullInclusion (Subcomplex.homOfLE (inf_le_left : fullSections q u P ≤ sections q u)) where
  mono := inferInstance
  exists_lift {T} f hf := by
    refine ⟨Subcomplex.lift (f ≫ (sections q u).ι) (le_inf ?_ (range_le_fullSubcomplex _ ?_)), ?_⟩
    · rintro n _ ⟨t, rfl⟩
      exact (f.app n t).2
    · intro t
      obtain ⟨s, hs⟩ := hf t
      change (f.app _ t).1 ∈ P
      rw [← hs]
      exact (vertex_mem_fullSubcomplex_iff _).1 s.2.2
    · rw [← cancel_mono (sections q u).ι, Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.lift_ι]

/-- A vertex that is a zero object of its fibre. -/
def IsFibreZero (q : X ⟶ S) (z : X _⦋0⦌) : Prop :=
  ∃ (s : S _⦋0⦌) (w : (fibre q s : SSet.{u}) _⦋0⦌),
    IsZeroVertex (fibre q s : SSet.{u}) w ∧ w.1 = z

variable [Quasicategory S]

/-- A vertex that is zero in its fibre is final over the fibration. -/
theorem IsFibreZero.isFinalOver (hq : IsCoCartesianFibration q) {z : X _⦋0⦌}
    (hz : IsFibreZero q z) : IsFinalOver q z := by
  have := hq.1
  obtain ⟨s, w, hw, rfl⟩ := hz
  exact hq.isFinalOver_of_isStronglyFinal_fibre ((isStronglyFinal_iff_isHomTerminal w).2 hw.2)

/-- A vertex that is zero in its fibre is initial over the fibration when coCartesian edges keep
such vertices. -/
theorem IsFibreZero.isInitialOver (hq : IsCoCartesianFibration q)
    (hzero : ∀ e : X _⦋1⦌, IsCoCartesianEdge q e → IsFibreZero q (X.δ 1 e) →
      IsFibreZero q (X.δ 0 e)) {z : X _⦋0⦌} (hz : IsFibreZero q z) : IsInitialOver q z := by
  have := hq.1
  refine hq.isInitialOver_of_isStronglyInitial_fibre fun z' e he => ?_
  have h' : IsFibreZero q (X.δ 0 e.edge) := hzero _ he (by rwa [e.src_eq])
  obtain ⟨s, w, hw, hw'⟩ := h'
  exact ⟨s, w, isStronglyInitial_of_isHomInitial hw.1, hw'.trans e.tgt_eq⟩

/-- **Zero sections.**  When each fibre has a zero object and coCartesian edges keep the zero
objects, there is a section whose values are zero objects of the fibres, all of whose edges are
coCartesian, and which is a zero object of every full simplicial set of sections containing
all sections with coCartesian edges. -/
theorem exists_isZeroVertex_fullSections (hq : IsCoCartesianFibration q)
    (hfib : ∀ s, ∃ w, IsZeroVertex (fibre q s : SSet.{u}) w)
    (hzero : ∀ e : X _⦋1⦌, IsCoCartesianEdge q e → IsFibreZero q (X.δ 1 e) →
      IsFibreZero q (X.δ 0 e))
    (u : K ⟶ S) (P : Set (((ihom K).obj X) _⦋0⦌))
    (hP : ∀ x : K ⟶ X, x ≫ q = u → (∀ e : K _⦋1⦌, IsCoCartesianEdge q (x.app _ e)) →
      homVertexEquiv K X x ∈ P) :
    ∃ z : (fullSections q u P : SSet.{u}) _⦋0⦌, IsZeroVertex (fullSections q u P : SSet.{u}) z ∧
      ∀ k : K _⦋0⦌, IsFibreZero q (((homVertexEquiv K X).symm z.1).app _ k) := by
  have := hq.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  choose w hw using hfib
  obtain ⟨f, hf⟩ := exists_hom_vertexSubcomplex fun k : K _⦋0⦌ => (w (u.app _ k)).1
  have hz : ∀ k : K _⦋0⦌, IsFibreZero q (w (u.app _ k)).1 := fun k => ⟨_, _, hw _, rfl⟩
  obtain ⟨x, hxf, hxu⟩ := IsFinalOver.exists_extension (vertexSubcomplex K)
    mem_vertexSubcomplex f u
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => by
      obtain ⟨v, rfl⟩ := exists_eq_map_const y
      change q.app d (f.app d _) = u.app d (K.map _ v)
      refine (congrArg (q.app d) (NatTrans.naturality_apply f
        (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (⟨v, mem_vertexSubcomplex v⟩ : (vertexSubcomplex K : SSet.{u}) _⦋0⦌))).trans ?_
      rw [hf, NatTrans.naturality_apply, (vertex_mem_fibre_iff q _ _).1 (w (u.app _ v)).2]
      exact (NatTrans.naturality_apply u _ v).symm))
    (fun m b _ _ => by rw [hf]; exact (hz _).isFinalOver hq)
  have hx : ∀ k, IsFibreZero q (x.app _ k) := fun k => by
    have e : x.app _ k = (w (u.app _ k)).1 :=
      (congrArg (fun φ : (vertexSubcomplex K : SSet.{u}) ⟶ _ =>
        φ.app _ ⟨k, mem_vertexSubcomplex k⟩) hxf).trans (hf k)
    exact e ▸ hz k
  have hedge : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (x.app _ e) := fun e => by
    obtain ⟨a, ha₁, haf, ha⟩ := hq.2 (x.app _ (K.δ 1 e)) (q.app _ (x.app _ e)) (by
      rw [← δ_naturality_apply, ← δ_naturality_apply])
    have hs : X.δ 1 (x.app _ e) = X.δ 1 a := by rw [ha₁, ← δ_naturality_apply]
    have ha₀ : IsFibreZero q (X.δ 0 a) := hzero a ha (ha₁ ▸ hx _)
    have he₀ : IsFibreZero q (X.δ 0 (x.app _ e)) := by
      rw [← δ_naturality_apply]
      exact hx _
    obtain ⟨T, hT₂, hT₁, hTq⟩ := IsFinalOver.exists_triangle a (x.app _ e) hs
      (S.σ 1 (q.app _ (x.app _ e)))
      ((δ_comp_σ_succ_apply (i := (1 : Fin 2)) _).trans haf.symm)
      (δ_comp_σ_self_apply (i := (1 : Fin 2)) _) (he₀.isFinalOver hq)
    let b := X.δ 0 T
    let s : S _⦋0⦌ := S.δ 0 (q.app _ (x.app _ e))
    have hb : q.app _ b = S.σ 0 s := by
      rw [δ_naturality_apply, hTq]
      exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _
    have hb₁ : X.δ 1 b = X.δ 0 a := by
      rw [← hT₂]
      exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) T).symm
    have hb₀ : X.δ 0 b = X.δ 0 (x.app _ e) := by
      rw [← hT₁]
      exact δ_comp_δ_self_apply (i := (0 : Fin 2)) T
    have hzv : ∀ {v : X _⦋0⦌}, IsFibreZero q v → q.app _ v = s →
        ∀ hm : v ∈ (fibre q s).obj (op ⦋0⦌),
          IsStronglyFinal (X := (fibre q s : SSet.{u})) ⟨v, hm⟩ := fun {v} hv hvs hm => by
      obtain ⟨s', w', hw', rfl⟩ := hv
      obtain rfl : s' = s := ((vertex_mem_fibre_iff q s' w'.1).1 w'.2).symm.trans hvs
      exact (isStronglyFinal_iff_isHomTerminal _).2 hw'.2
    have hb' : ∀ i : Fin 2, q.app _ (X.δ i b) = s := fun i => by
      rw [δ_naturality_apply, hb]
      fin_cases i
      · exact δ_comp_σ_self_apply (i := (0 : Fin 1)) s
      · exact δ_comp_σ_succ_apply (i := (0 : Fin 1)) s
    have hbs : b ∈ (fibre q s).obj (op ⦋1⦌) := by
      refine (range_le_fibre q s (SSet.yonedaEquiv.symm b) ?_) _ ⟨SSet.yonedaEquiv (𝟙 _),
        SSet.yonedaEquiv_symm_app_id b⟩
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hb]
      exact congrArg (fun ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => S.map ψ.op s) (Subsingleton.elim _ _)
    let b' : Edge (X := (fibre q s : SSet.{u}))
        ⟨X.δ 1 b, (fibre q s).map (SimplexCategory.δ 1).op hbs⟩
        ⟨X.δ 0 b, (fibre q s).map (SimplexCategory.δ 0).op hbs⟩ :=
      Edge.mk ⟨b, hbs⟩ rfl rfl
    obtain ⟨I⟩ := (IsStronglyFinal.isInvertibleEdge (hzv (hb₁.symm ▸ ha₀) (hb' 1) _)
      (hzv (hb₀.symm ▸ he₀) (hb' 0) _) b').nonempty_invStruct
    have := IsCoCartesianEdge.long_of_triangle hq.1 T (hT₂.symm ▸ ha)
      (isCoCartesianEdge_of_invStruct q ⟨(I.map (fibre q s).ι).ofEq rfl⟩)
    rwa [hT₁] at this
  have hmem : homVertexEquiv K X x ∈ (sections q u).obj (op ⦋0⦌) := by
    rw [vertex_mem_fibre_iff]
    exact congrArg (homVertexEquiv K S) hxu
  let z : (fullSections q u P : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv K X x, hmem, (vertex_mem_fullSubcomplex_iff _).2 (hP x hxu hedge)⟩
  have hzk : ∀ k : K _⦋0⦌, IsFibreZero q (((homVertexEquiv K X).symm z.1).app _ k) := fun k => by
    rw [Equiv.symm_apply_apply]
    exact hx k
  let x' : (sections q u : SSet.{u}) _⦋0⦌ := ⟨homVertexEquiv K X x, hmem⟩
  have hi := isStronglyInitial_sections x' fun k => (hzk k).isInitialOver hq hzero
  have ht := isStronglyFinal_sections x' fun k => (hzk k).isFinalOver hq
  have : Quasicategory ((ihom K).obj X) := inferInstance
  refine ⟨z, ?_, hzk⟩
  refine (isFullInclusion_fullSections q u P).isZeroVertex_of_app
    (show IsZeroVertex (sections q u : SSet.{u}) x' from
      ⟨hi.isHomInitial, (isStronglyFinal_iff_isHomTerminal x').1 ht⟩)

end InfinityCat
