import Canon.InfinityCat.CoCartesian
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A cone over a simplicial Eilenberg–MacLane space

The simplices of `triangleCone` over a simplex `φ` of `Δ[1]` are the colourings of triangles by
`ZMod 2` that vanish on the degenerate triangles and on the triangles with a vertex over `0`, and
whose sum over the faces of each tetrahedron over `1` vanishes. So the fibre over `0` is a point
and the fibre over `1` is a space `K(ZMod 2, 2)`, which is simply connected and not contractible.

The projection is an inner fibration, and the edge `spine` from the one fibre to the other has
the fillers of the horns `Λ[2, 0]` and `Λ[3, 0]`, but not of `Λ[4, 0]`: the horns of the two
lowest dimensions do not suffice for a coCartesian morphism.

## Main results

* `FoundationalLemmas.TriangleCone.innerFibration_proj`: the projection is an inner fibration.
* `FoundationalLemmas.TriangleCone.exists_filler_low`: the fillers in dimensions two and three.
* `FoundationalLemmas.TriangleCone.not_isCoCartesianEdge_spine`: a horn `Λ[4, 0]` has none.
-/

open CategoryTheory SSet Simplicial Opposite Function

namespace FoundationalLemmas.TriangleCone

/-- A colouring of the triangles of a simplex `φ` of `Δ[1]` vanishes on the degenerate triangles
and on those with a vertex over `0`, and is a cocycle on the tetrahedra over `1`. -/
structure IsCocycle {n : SimplexCategory} (φ : n ⟶ ⦋1⦌) (c : (⦋2⦌ ⟶ n) → ZMod 2) : Prop where
  /-- Degenerate triangles have colour zero. -/
  degenerate (e : ⦋2⦌ ⟶ n) : ¬ Injective e.toOrderHom → c e = 0
  /-- Triangles with a vertex over `0` have colour zero. -/
  overZero (e : ⦋2⦌ ⟶ n) : φ.toOrderHom (e.toOrderHom 0) = 0 → c e = 0
  /-- The colours of the faces of a tetrahedron over `1` add up to zero. -/
  cocycle (y : ⦋3⦌ ⟶ n) : φ.toOrderHom (y.toOrderHom 0) = 1 →
    ∑ j, c (SimplexCategory.δ j ≫ y) = 0

/-- The cone over the simplicial set of the normalised `2`-cocycles modulo `2`. -/
abbrev triangleCone : SSet.{0} where
  obj n := {s : (n.unop ⟶ ⦋1⦌) × ((⦋2⦌ ⟶ n.unop) → ZMod 2) // IsCocycle s.1 s.2}
  map θ := ↾fun s ↦ ⟨(θ.unop ≫ s.1.1, fun e ↦ s.1.2 (e ≫ θ.unop)),
    fun e he ↦ s.2.degenerate _ fun h ↦ he fun a b hab ↦ h (congrArg θ.unop.toOrderHom hab),
    fun e he ↦ s.2.overZero _ he,
    fun y hy ↦ by simpa only [Category.assoc] using s.2.cocycle (y ≫ θ.unop) hy⟩
  map_id _ := ConcreteCategory.ext_apply fun s ↦
    Subtype.ext (Prod.ext (Category.id_comp _)
      (funext fun e ↦ congrArg s.1.2 (Category.comp_id e)))
  map_comp f g := ConcreteCategory.ext_apply fun s ↦
    Subtype.ext (Prod.ext (Category.assoc g.unop f.unop s.1.1)
      (funext fun e ↦ congrArg s.1.2 (Category.assoc e g.unop f.unop).symm))

/-- The projection of the cone to the interval. -/
def proj : triangleCone ⟶ Δ[1] where
  app _ := ↾fun s ↦ stdSimplex.objEquiv.symm s.1.1
  naturality _ _ _ := rfl

/-- The edge from the cone point to the base point of the fibre over `1`. -/
def spine : triangleCone _⦋1⦌ :=
  ⟨(𝟙 _, fun _ ↦ 0), fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩

/-- A colouring that vanishes on the degenerate triangles is a cocycle on degenerate
tetrahedra. -/
theorem sum_face_eq_zero_of_not_injective {n : SimplexCategory} {c : (⦋2⦌ ⟶ n) → ZMod 2}
    (hc : ∀ e : ⦋2⦌ ⟶ n, ¬ Injective e.toOrderHom → c e = 0) {y : ⦋3⦌ ⟶ n}
    (hy : ¬ Injective y.toOrderHom) : ∑ j, c (SimplexCategory.δ j ≫ y) = 0 := by
  obtain ⟨i, g, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective y hy
  have h (k : Fin 4) (h₀ : k ≠ i.castSucc) (h₁ : k ≠ i.succ) :
      c (SimplexCategory.δ k ≫ SimplexCategory.σ i ≫ g) = 0 := by
    refine hc _ fun hinj ↦ ?_
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq h₀.symm
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq h₁.symm
    have hab : a = b := hinj <| congrArg g.toOrderHom <| show
        Fin.predAbove i (k.succAbove a) = Fin.predAbove i (k.succAbove b) by
      rw [ha, hb, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
    exact absurd (ha.symm.trans ((congrArg _ hab).trans hb)) (Fin.castSucc_lt_succ).ne
  rw [Fintype.sum_eq_add i.castSucc i.succ (Fin.castSucc_lt_succ).ne fun k hk ↦ h k hk.1 hk.2,
    SimplexCategory.δ_comp_σ_self_assoc, SimplexCategory.δ_comp_σ_succ_assoc,
    CharTwo.add_self_eq_zero]

section Extension

variable {m : ℕ} (A : (Δ[m] : SSet.{0}).Subcomplex) (σ₀ : (A : SSet.{0}) ⟶ triangleCone)

open Classical in
/-- The colour of a triangle of a simplex: the given one in `A`, and `d` outside. -/
noncomputable def colour (d : (⦋2⦌ ⟶ ⦋m⦌) → ZMod 2) (e : ⦋2⦌ ⟶ ⦋m⦌) : ZMod 2 :=
  if he : stdSimplex.objEquiv.symm e ∈ A.obj (op ⦋2⦌) then (σ₀.app _ ⟨_, he⟩).1.2 (𝟙 _) else d e

/-- On `A` the colour is the given one. -/
theorem colour_comp (d : (⦋2⦌ ⟶ ⦋m⦌) → ZMod 2) {n : SimplexCategory} (x : n ⟶ ⦋m⦌)
    (hx : stdSimplex.objEquiv.symm x ∈ A.obj (op n)) (e : ⦋2⦌ ⟶ n) :
    colour A σ₀ d (e ≫ x) = (σ₀.app _ ⟨_, hx⟩).1.2 e := by
  have he : stdSimplex.objEquiv.symm (e ≫ x) ∈ A.obj (op ⦋2⦌) := A.map e.op hx
  rw [colour, dif_pos he]
  exact (congrArg (fun s ↦ s.1.2 (𝟙 _)) (NatTrans.naturality_apply σ₀ e.op ⟨_, hx⟩)).trans
    (congrArg (σ₀.app _ ⟨_, hx⟩).1.2 (Category.id_comp e))

/-- A map on `A` over a simplex of `Δ[1]` sends a face in `A` over the face of that simplex. -/
theorem shape_app {τ : Δ[m] ⟶ Δ[1]} (h : σ₀ ≫ proj = A.ι ≫ τ) {n : SimplexCategory}
    (x : n ⟶ ⦋m⦌) (hx : stdSimplex.objEquiv.symm x ∈ A.obj (op n)) :
    (σ₀.app _ ⟨_, hx⟩).1.1 = x ≫ stdSimplex.objEquiv (SSet.yonedaEquiv τ) := by
  apply stdSimplex.objEquiv.symm.injective
  refine (congrArg (fun f ↦ f.app (op n) ⟨stdSimplex.objEquiv.symm x, hx⟩) h).trans ?_
  change τ.app _ (stdSimplex.objEquiv.symm x) = _
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply τ]
  rfl

/-- A colouring of the triangles outside `A` extends a map on `A` over a simplex of `Δ[1]` if it
is normalised there and is a cocycle on the nondegenerate tetrahedra outside `A`. -/
theorem exists_filler (τ : Δ[m] ⟶ Δ[1]) (h : σ₀ ≫ proj = A.ι ≫ τ)
    (d : (⦋2⦌ ⟶ ⦋m⦌) → ZMod 2)
    (hdeg : ∀ e : ⦋2⦌ ⟶ ⦋m⦌, stdSimplex.objEquiv.symm e ∉ A.obj (op ⦋2⦌) →
      ¬ Injective e.toOrderHom → d e = 0)
    (hzero : ∀ e : ⦋2⦌ ⟶ ⦋m⦌, stdSimplex.objEquiv.symm e ∉ A.obj (op ⦋2⦌) →
      (stdSimplex.objEquiv (yonedaEquiv τ)).toOrderHom (e.toOrderHom 0) = 0 → d e = 0)
    (hcoc : ∀ y : ⦋3⦌ ⟶ ⦋m⦌, stdSimplex.objEquiv.symm y ∉ A.obj (op ⦋3⦌) →
      Injective y.toOrderHom →
      (stdSimplex.objEquiv (yonedaEquiv τ)).toOrderHom (y.toOrderHom 0) = 1 →
      ∑ j, colour A σ₀ d (SimplexCategory.δ j ≫ y) = 0) :
    ∃ σ : Δ[m] ⟶ triangleCone, A.ι ≫ σ = σ₀ ∧ σ ≫ proj = τ := by
  set φ := stdSimplex.objEquiv (yonedaEquiv τ)
  set c := colour A σ₀ d with hc
  have hdeg' (e : ⦋2⦌ ⟶ ⦋m⦌) (he : ¬ Injective e.toOrderHom) : c e = 0 := by
    by_cases hA : stdSimplex.objEquiv.symm e ∈ A.obj (op ⦋2⦌)
    · obtain ⟨i, g, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective e he
      have hg : stdSimplex.objEquiv.symm g ∈ A.obj (op ⦋1⦌) := by
        have := A.map (SimplexCategory.δ i.castSucc).op hA
        change stdSimplex.objEquiv.symm (SimplexCategory.δ i.castSucc ≫ SimplexCategory.σ i ≫ g)
          ∈ A.obj (op ⦋1⦌) at this
        rwa [SimplexCategory.δ_comp_σ_self_assoc] at this
      rw [hc, colour_comp A σ₀ d g hg]
      refine (σ₀.app _ ⟨_, hg⟩).2.degenerate _ fun hinj ↦ ?_
      exact (Fin.castSucc_lt_succ).ne <| hinj <| show
        Fin.predAbove i i.castSucc = Fin.predAbove i i.succ by
          rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
    · rw [hc, colour, dif_neg hA, hdeg e hA he]
  have hcocycle : IsCocycle φ c := by
    refine ⟨hdeg', fun e he ↦ ?_, fun y hy ↦ ?_⟩
    · by_cases hA : stdSimplex.objEquiv.symm e ∈ A.obj (op ⦋2⦌)
      · rw [← Category.id_comp e, hc, colour_comp A σ₀ d e hA]
        refine (σ₀.app _ ⟨_, hA⟩).2.overZero _ ?_
        rw [shape_app A σ₀ h e hA]
        exact he
      · rw [hc, colour, dif_neg hA, hzero e hA he]
    · by_cases hA : stdSimplex.objEquiv.symm y ∈ A.obj (op ⦋3⦌)
      · simp only [hc, colour_comp A σ₀ d y hA]
        refine (Finset.sum_congr rfl fun j _ ↦ by rw [Category.comp_id]).trans
          ((σ₀.app _ ⟨_, hA⟩).2.cocycle (𝟙 _) ?_)
        rw [shape_app A σ₀ h y hA]
        exact hy
      · by_cases hi : Injective y.toOrderHom
        · exact hcoc y hA hi hy
        · exact sum_face_eq_zero_of_not_injective hdeg' hi
  refine ⟨yonedaEquiv.symm ⟨(φ, c), hcocycle⟩, ?_, ?_⟩
  · refine NatTrans.ext (funext fun ⟨n⟩ ↦ ConcreteCategory.ext_apply fun ⟨x, hx⟩ ↦ ?_)
    obtain ⟨x, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (shape_app A σ₀ h x hx).symm
    · exact funext fun e ↦ colour_comp A σ₀ d x hx e
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact stdSimplex.objEquiv.symm_apply_apply _

end Extension

/-- A face of a simplex lies in a horn unless its vertices and the vertex of the horn are all
the vertices. -/
theorem mem_horn {n : SimplexCategory} {m : ℕ} (i : Fin (m + 1)) (x : n ⟶ ⦋m⦌) :
    stdSimplex.objEquiv.symm x ∈ (Λ[m, i] : (Δ[m] : SSet.{0}).Subcomplex).obj (op n) ↔
      Set.range x.toOrderHom ∪ {i} ≠ Set.univ :=
  Iff.rfl

/-- The faces of codimension one in a horn are all but the one opposite to its vertex. -/
theorem δ_mem_horn {k : ℕ} (i j : Fin (k + 2)) :
    stdSimplex.objEquiv.symm (SimplexCategory.δ j) ∈
      (Λ[k + 1, i] : (Δ[k + 1] : SSet.{0}).Subcomplex).obj (op ⦋k⦌) ↔ j ≠ i := by
  rw [mem_horn]
  refine ⟨fun h hji ↦ h ?_, fun hji hu ↦ ?_⟩
  · subst hji
    exact (congrArg (· ∪ {j}) (Fin.range_succAbove j)).trans (Set.compl_union_self _)
  · rcases (Set.ext_iff.1 hu j).2 trivial with ⟨a, ha⟩ | h
    · exact Fin.succAbove_ne j a ha
    · exact hji h

/-- A face outside a horn has enough vertices to cover the others. -/
theorem le_of_not_mem_horn {k m : ℕ} (i : Fin (m + 1)) (x : ⦋k⦌ ⟶ ⦋m⦌)
    (hx : stdSimplex.objEquiv.symm x ∉
      (Λ[m, i] : (Δ[m] : SSet.{0}).Subcomplex).obj (op ⦋k⦌)) : m ≤ k + 1 := by
  rw [mem_horn, not_not] at hx
  have h := congrArg Set.ncard hx
  have h' := Set.ncard_union_le (Set.range x.toOrderHom) {i}
  have h'' : (Set.range x.toOrderHom).ncard ≤ k + 1 := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  simp only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, Set.ncard_singleton]
    at h h'
  omega

/-- A nondegenerate face of codimension one outside a horn is the face of the horn. -/
theorem eq_δ_of_not_mem_horn {k : ℕ} (i : Fin (k + 2)) (x : ⦋k⦌ ⟶ ⦋k + 1⦌)
    (hinj : Injective x.toOrderHom)
    (hx : stdSimplex.objEquiv.symm x ∉
      (Λ[k + 1, i] : (Δ[k + 1] : SSet.{0}).Subcomplex).obj (op ⦋k⦌)) :
    x = SimplexCategory.δ i := by
  rw [mem_horn, not_not] at hx
  have hi : i ∉ Set.range x.toOrderHom := by
    intro hi
    rw [Set.union_singleton, Set.insert_eq_of_mem hi] at hx
    have h := congrArg Set.ncard hx
    rw [Set.ncard_range_of_injective hinj] at h
    simp at h
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_)
  refine ((x.toOrderHom.monotone.strictMono_of_injective hinj).range_inj
    (Fin.strictMono_succAbove i)).1 ?_
  rw [Fin.range_succAbove]
  ext j
  refine ⟨fun hj hji ↦ hi (Set.mem_singleton_iff.1 hji ▸ hj), fun hj ↦ ?_⟩
  exact ((Set.ext_iff.1 hx j).2 trivial).resolve_right hj

/-- The faces of a four-simplex, counted by their own faces, count every triangle twice. -/
theorem sum_face_face (c : (⦋2⦌ ⟶ ⦋4⦌) → ZMod 2) :
    ∑ j : Fin 5, ∑ k : Fin 4, c (SimplexCategory.δ k ≫ SimplexCategory.δ j) = 0 := by
  have h (a : Fin 4) (b : Fin 4) (hab : a ≤ b) :
      c (SimplexCategory.δ a ≫ SimplexCategory.δ b.succ) =
        c (SimplexCategory.δ b ≫ SimplexCategory.δ a.castSucc) :=
    congrArg c (SimplexCategory.δ_comp_δ hab)
  have h00 := h 0 0 (by decide); have h01 := h 0 1 (by decide); have h02 := h 0 2 (by decide)
  have h03 := h 0 3 (by decide); have h11 := h 1 1 (by decide); have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide); have h22 := h 2 2 (by decide); have h23 := h 2 3 (by decide)
  have h33 := h 3 3 (by decide)
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_one_eq_two,
    Fin.reduceSucc, Fin.reduceCastSucc] at h00 h01 h02 h03 h11 h12 h13 h22 h23 h33
  simp only [Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc]
  have two : (2 : ZMod 2) = 0 := CharTwo.two_eq_zero
  linear_combination h00 + h01 + h02 + h03 + h11 + h12 + h13 + h22 + h23 + h33 +
    (c (SimplexCategory.δ 0 ≫ SimplexCategory.δ 0) + c (SimplexCategory.δ 1 ≫ SimplexCategory.δ 0)
      + c (SimplexCategory.δ 2 ≫ SimplexCategory.δ 0)
      + c (SimplexCategory.δ 3 ≫ SimplexCategory.δ 0)
      + c (SimplexCategory.δ 1 ≫ SimplexCategory.δ 1)
      + c (SimplexCategory.δ 2 ≫ SimplexCategory.δ 1)
      + c (SimplexCategory.δ 3 ≫ SimplexCategory.δ 1)
      + c (SimplexCategory.δ 2 ≫ SimplexCategory.δ 2)
      + c (SimplexCategory.δ 3 ≫ SimplexCategory.δ 2)
      + c (SimplexCategory.δ 3 ≫ SimplexCategory.δ 3)) * two

open Classical in
/-- The projection of the cone to the interval is an inner fibration. -/
theorem innerFibration_proj : InnerFibration proj := by
  refine ⟨fun _ _ _ hh ↦ ?_⟩
  obtain ⟨i, hi0, hin⟩ := hh
  rename_i k
  refine ⟨fun {σ₀ τ} sq ↦ ?_⟩
  set φ := stdSimplex.objEquiv (yonedaEquiv τ)
  suffices ∃ σ : Δ[k + 2] ⟶ triangleCone, Λ[k + 2, i].ι ≫ σ = σ₀ ∧ σ ≫ proj = τ by
    obtain ⟨σ, h₁, h₂⟩ := this
    exact ⟨⟨{ l := σ, fac_left := h₁, fac_right := h₂ }⟩⟩
  rcases eq_or_ne k 1 with rfl | hk
  · -- the missing face takes the colour that closes the tetrahedron
    let v := ∑ j ∈ Finset.univ.erase i, colour _ σ₀ (fun _ ↦ 0) (SimplexCategory.δ j)
    refine exists_filler _ σ₀ τ sq.w
      (fun e ↦ if Injective e.toOrderHom ∧ φ.toOrderHom (e.toOrderHom 0) ≠ 0 then v else 0)
      (fun e _ he ↦ if_neg fun h ↦ he h.1) (fun e _ he ↦ if_neg fun h ↦ h.2 he) fun y _ hy h1 ↦ ?_
    obtain rfl : y = 𝟙 _ := by
      have := SimplexCategory.mono_iff_injective.2 hy
      exact SimplexCategory.eq_id_of_mono _
    simp only [Category.comp_id]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), colour,
      dif_neg fun h ↦ (δ_mem_horn i i).1 h rfl, if_pos]
    · rw [show (∑ j ∈ Finset.univ.erase i, colour _ σ₀ _ (SimplexCategory.δ j)) = v from
        Finset.sum_congr rfl fun j hj ↦ ?_, CharTwo.add_self_eq_zero]
      simp only [colour, dif_pos ((δ_mem_horn i j).2 (Finset.ne_of_mem_erase hj))]
    · refine ⟨Fin.succAbove_right_injective, ?_⟩
      have h0 : (SimplexCategory.δ i).toOrderHom 0 = 0 := Fin.succAbove_ne_zero_zero hi0.ne'
      rw [h0]
      exact fun h0 ↦ absurd (h0.symm.trans h1) (by decide)
  refine exists_filler _ σ₀ τ sq.w (fun _ ↦ 0) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    fun y hy hinj h1 ↦ ?_
  have h3 : 3 ≤ k + 2 := by
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin, SimplexCategory.len_mk] at this
    omega
  have h4 := le_of_not_mem_horn i y hy
  obtain rfl : k = 2 := by omega
  obtain rfl := eq_δ_of_not_mem_horn i y hinj hy
  -- the other tetrahedra of the four-simplex lie in the horn and have all vertices over `1`
  have hall := sum_face_face (colour _ σ₀ fun _ ↦ 0)
  rwa [Fintype.sum_eq_single i fun j hj ↦ ?_] at hall
  have hmem := (δ_mem_horn i j).2 hj
  simp only [colour_comp _ σ₀ _ _ hmem]
  refine (Finset.sum_congr rfl fun l _ ↦ by rw [Category.comp_id]).trans
    ((σ₀.app _ ⟨_, hmem⟩).2.cocycle (𝟙 _) ?_)
  rw [shape_app _ σ₀ sq.w _ hmem]
  have h0 : (SimplexCategory.δ i).toOrderHom 0 = 0 := Fin.succAbove_ne_zero_zero hi0.ne'
  rw [h0] at h1
  exact le_antisymm (Fin.le_last _) (h1.symm.trans_le (φ.toOrderHom.monotone (Fin.zero_le _)))

/-- Over the interval, the horns `Λ[2, 0]` and `Λ[3, 0]` that begin with `spine` have fillers. -/
theorem exists_filler_low (n : ℕ) (hn : n ≤ 1) (σ₀ : (Λ[n + 2, 0] : SSet.{0}) ⟶ triangleCone)
    (τ : Δ[n + 2] ⟶ Δ[1]) (h : σ₀ ≫ proj = Λ[n + 2, 0].ι ≫ τ)
    (he : σ₀.app _ (InfinityCat.hornInitialEdge n) = spine) :
    ∃ σ : Δ[n + 2] ⟶ triangleCone, Λ[n + 2, 0].ι ≫ σ = σ₀ ∧ σ ≫ proj = τ := by
  refine exists_filler _ σ₀ τ h (fun _ ↦ 0) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    fun y _ hinj h1 ↦ ?_
  exfalso
  have hk := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin, SimplexCategory.len_mk] at hk
  obtain rfl : n = 1 := by omega
  obtain rfl : y = 𝟙 _ := by
    have := SimplexCategory.mono_iff_injective.2 hinj
    exact SimplexCategory.eq_id_of_mono _
  have h0 := congrArg (fun f ↦ f.app (op ⦋1⦌) (InfinityCat.hornInitialEdge 1)) h
  have h0' : τ.app _ (InfinityCat.hornInitialEdge 1).1 = proj.app _ spine :=
    h0.symm.trans (congrArg (proj.app _) he)
  rw [← yonedaEquiv.symm_apply_apply τ] at h0'
  have h00 := congrArg (fun s : Δ[1] _⦋1⦌ ↦ (stdSimplex.objEquiv s).toOrderHom 0) h0'
  exact absurd (h00.symm.trans h1) (by decide)

/-- The colour one on the triangle `1, 2, 3`, zero on the other triangles. -/
def markedColour (e : ⦋2⦌ ⟶ ⦋4⦌) : ZMod 2 :=
  if e.toOrderHom 0 = 1 ∧ e.toOrderHom 1 = 2 ∧ e.toOrderHom 2 = 3 then 1 else 0

/-- The simplex of the interval with the first vertex alone over `0`. -/
def coneShape : ⦋4⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom ⟨fun a ↦ if a = 0 then 0 else 1, by decide⟩

/-- A colour one triangle has three vertices over `1`. -/
theorem markedColour_eq_zero {e : ⦋2⦌ ⟶ ⦋4⦌}
    (he : ¬ Injective e.toOrderHom ∨ coneShape.toOrderHom (e.toOrderHom 0) = 0) :
    markedColour e = 0 := by
  refine if_neg fun h ↦ ?_
  rcases he with he | he
  · refine he fun a b hab ↦ ?_
    fin_cases a <;> fin_cases b <;> first | rfl | (simp_all)
  · rw [h.1] at he
    exact absurd he (by decide)

/-- The horn `Λ[4, 0]` that begins with `spine` and in which `markedColour` is the colouring. -/
def markedHorn : (Λ[4, 0] : SSet.{0}) ⟶ triangleCone where
  app n := ↾fun x ↦ ⟨(stdSimplex.objEquiv x.1 ≫ coneShape,
      fun e ↦ markedColour (e ≫ stdSimplex.objEquiv x.1)),
    fun e he ↦ markedColour_eq_zero
      (Or.inl fun h ↦ he fun a b hab ↦
        h (congrArg (stdSimplex.objEquiv x.1).toOrderHom hab)),
    fun e he ↦ markedColour_eq_zero (Or.inr he),
    fun y hy ↦ by
      simp only [Category.assoc]
      refine sum_face_eq_zero_of_not_injective (fun e he ↦ markedColour_eq_zero (Or.inl he)) ?_
      intro hinj
      set z := y ≫ stdSimplex.objEquiv x.1 with hz
      have hmem : stdSimplex.objEquiv.symm z ∈ (Λ[4, 0] : (Δ[4] : SSet.{0}).Subcomplex).obj _ :=
        (Λ[4, 0] : (Δ[4] : SSet.{0}).Subcomplex).map y.op x.2
      rw [mem_horn] at hmem
      have hsm := z.toOrderHom.monotone.strictMono_of_injective hinj
      have h0 : z.toOrderHom 0 ≠ 0 := fun h ↦ by
        change coneShape.toOrderHom (z.toOrderHom 0) = 1 at hy
        rw [h] at hy
        exact absurd hy (by decide)
      have h1 : z.toOrderHom 0 < z.toOrderHom 1 := hsm (show (0 : Fin 4) < 1 by decide)
      have h2 : z.toOrderHom 1 < z.toOrderHom 2 := hsm (show (1 : Fin 4) < 2 by decide)
      have h3 : z.toOrderHom 2 < z.toOrderHom 3 := hsm (show (2 : Fin 4) < 3 by decide)
      have key : ∀ a b c d : Fin 5, a ≠ 0 → a < b → b < c → c < d →
          a = 1 ∧ b = 2 ∧ c = 3 ∧ d = 4 := by
        intro a b c d
        simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.coe_ofNat_eq_mod]
        omega
      have := key _ _ _ _ h0 h1 h2 h3
      refine hmem (Set.eq_univ_iff_forall.2 fun a ↦ ?_)
      fin_cases a
      exacts [Or.inr rfl, Or.inl ⟨0, this.1⟩, Or.inl ⟨1, this.2.1⟩, Or.inl ⟨2, this.2.2.1⟩,
        Or.inl ⟨3, this.2.2.2⟩]⟩
  naturality _ _ θ := ConcreteCategory.ext_apply fun x ↦
    Subtype.ext (Prod.ext (Category.assoc θ.unop (stdSimplex.objEquiv x.1) coneShape)
      (funext fun e ↦ congrArg markedColour (Category.assoc e θ.unop _).symm))

/-- The horn begins with `spine`. -/
theorem markedHorn_initialEdge :
    markedHorn.app _ (InfinityCat.hornInitialEdge 2) = spine := by
  refine Subtype.ext (Prod.ext ?_ (funext fun e ↦ ?_))
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a ↦ ?_))
    fin_cases a <;> rfl
  · refine markedColour_eq_zero (Or.inl fun h ↦ ?_)
    have := Fintype.card_le_of_injective e.toOrderHom fun a b hab ↦
      h (congrArg (stdSimplex.objEquiv (InfinityCat.hornInitialEdge.{0} 2).1).toOrderHom hab)
    simp at this

/-- The edge `spine` is not coCartesian for the projection: the marked horn has no filler. -/
theorem not_isCoCartesianEdge_spine : ¬ InfinityCat.IsCoCartesianEdge proj spine := by
  intro H
  obtain ⟨σ, hσ, hσp⟩ := H 2 markedHorn (yonedaEquiv.symm (stdSimplex.objEquiv.symm coneShape))
    rfl markedHorn_initialEdge
  set s := yonedaEquiv σ with hs
  have hφ : s.1.1 = coneShape := by
    apply stdSimplex.objEquiv.symm.injective
    have := congrArg yonedaEquiv hσp
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
    exact this
  have hc (j : Fin 4) : s.1.2 (SimplexCategory.δ j ≫ SimplexCategory.δ 0) =
      markedColour (SimplexCategory.δ j ≫ SimplexCategory.δ 0) := by
    have hmem : stdSimplex.objEquiv.symm (SimplexCategory.δ j ≫ SimplexCategory.δ 0) ∈
        (Λ[4, 0] : (Δ[4] : SSet.{0}).Subcomplex).obj (op ⦋2⦌) :=
      Classical.not_not.1 fun h ↦ absurd (le_of_not_mem_horn _ _ h) (by decide)
    have h := congrArg (fun t ↦ t.1.2 (𝟙 _))
      (congrArg (fun f ↦ f.app (op ⦋2⦌) ⟨_, hmem⟩) hσ)
    rw [← yonedaEquiv.symm_apply_apply σ] at h
    exact h
  have h := s.2.cocycle (SimplexCategory.δ 0) (by rw [hφ]; rfl)
  simp only [hc] at h
  exact absurd h (by decide)

end FoundationalLemmas.TriangleCone
