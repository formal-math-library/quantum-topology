import Canon.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Mathlib.Data.Fintype.Pi

/-!
# The tangent lines of families of tangles in space

For families of curves in boxes of `ℝ³`, transverse to the cuts: a curve avoids the intervals of
the first two directions, because it has only one dimension to offer, and over an interval of the
last direction it has a tangent vector of height one.  The tangent space of a transverse preimage
is the preimage of the tangent space.

## Main results

* `HigherFusion.mem_tangentSpace_preimage_iff`: tangent spaces of preimages.
* `HigherFusion.not_mem_slab_of_ne_two`: curves avoid the intervals of the first two directions.
* `HigherFusion.exists_vertical_tangent`: over an interval of heights a curve is not horizontal.
-/

open HigherBord

namespace HigherFusion

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- When a local equation `G` of `M'` has as derivative the derivative of a local equation `F` of
`M` after `D`, a vector is tangent to `M'` exactly when its image under `D` is tangent to `M`. -/
theorem mem_tangentSpace_preimage_iff [CompleteSpace E] [CompleteSpace E'] {M : Set E}
    {M' : Set E'} {y : E} {x : E'} {c : ℕ} {F : E → Fin c → ℝ} {G : E' → Fin c → ℝ}
    (hF : IsLocalEquation M y F) (hy : y ∈ M) (hG : IsLocalEquation M' x G) (hx : x ∈ M')
    {D : E' → E} (hd : ∀ e, fderiv ℝ G x e = fderiv ℝ F y (D e)) (e : E') :
    e ∈ tangentSpace M' x ↔ D e ∈ tangentSpace M y := by
  rw [tangentSpace_eq_ker hG hx, tangentSpace_eq_ker hF hy]
  simp [hd]

/-- Where `p` is submersive on `M` onto `T`, every vector of `T` is the image of a tangent
vector. -/
theorem exists_mem_tangentSpace [CompleteSpace E] {d : ℕ} {M : Set E} {x : E} {G : Type*}
    [AddCommGroup G] [Module ℝ G] {p : E →ₗ[ℝ] G} {T : Submodule ℝ G}
    (h : IsSubmersiveOnAt d M p T x) {w : G} (hw : w ∈ T) :
    ∃ e ∈ tangentSpace M x, p e = w := by
  obtain ⟨hx, c, F, -, hF, -, hT⟩ := h
  obtain ⟨e, he, hpe⟩ := hT w hw
  exact ⟨e, by rw [tangentSpace_eq_ker hF hx]; simpa using he, hpe⟩

/-- A linear map that is constant on a submanifold kills its tangent vectors. -/
theorem map_eq_zero_of_mem_tangentSpace [CompleteSpace E] {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {M : Set E} {x : E} {c : ℕ} {F : E → Fin c → ℝ}
    (hF : IsLocalEquation M x F) (hx : x ∈ M) (L : E →L[ℝ] F') (hL : ∀ y ∈ M, L y = L x)
    {v : E} (hv : v ∈ tangentSpace M x) : L v = 0 := by
  rw [tangentSpace_eq_ker hF hx] at hv
  obtain ⟨γ, hγ, -, hγM⟩ := hF.exists_curve hx (by simpa using hv)
  have h : HasDerivAt (fun t => L (γ t)) (L v) 0 := L.hasFDerivAt.comp_hasDerivAt 0 hγ
  exact h.unique ((hasDerivAt_const 0 (L x)).congr_of_eventuallyEq
    (hγM.mono fun t ht => hL _ ht))

variable {k : Fin 3 → ℕ} {l : ℕ}

/-- A family of curves in boxes of `ℝ³` meets no interval of the first two directions. -/
theorem not_mem_slab_of_ne_two (σ : PBordSimplex 0 1 3 k l) {i : Fin 3} (hi : i ≠ 2)
    {x : Total 0 3 l} (hx : x ∈ σ.M) (j : Fin (k i + 1)) :
    ¬ ((σ.I i).a j x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).b j x.2.2) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨-, c, F, hc, ⟨-, hsurj, -⟩, -, honto⟩ := σ.cut_submersive i j x hx h₁ h₂
  set L : Ambient 0 3 l →ₗ[ℝ] Fin c → ℝ := (fderiv ℝ F x.toAmbient).toLinearMap
  have hr : LinearMap.range L = ⊤ := LinearMap.range_eq_top.2 hsurj
  have hker := LinearMap.finrank_range_add_finrank_ker L
  rw [hr, finrank_top, Module.finrank_fin_fun] at hker
  have hle : (Submodule.prod (⊤ : Submodule ℝ ({j : Fin 3 // i ≤ j} → ℝ))
      (simplexDirection l)) ≤ (LinearMap.ker L).map (cutProj 0 3 l i) := fun w hw => by
    obtain ⟨e, he, hpe⟩ := honto w hw
    exact ⟨e, he, hpe⟩
  have h := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
  have hincl : LinearMap.range ((LinearMap.id : ({j : Fin 3 // i ≤ j} → ℝ) →ₗ[ℝ] _).prodMap
      (simplexDirection l).subtype) =
      Submodule.prod ⊤ (simplexDirection l) := by
    rw [LinearMap.range_prodMap, LinearMap.range_id, Submodule.range_subtype]
  rw [← hincl, LinearMap.finrank_range_of_inj
    (Prod.map_injective.2 ⟨Function.injective_id, Subtype.val_injective⟩), Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, finrank_simplexDirection_eq] at h
  have hdim := finrank_ambient 0 3 l
  have hcard : 2 ≤ Fintype.card {j : Fin 3 // i ≤ j} := by
    fin_cases i
    · decide
    · decide
    · exact absurd rfl hi
  omega

/-- Over an interval of the last direction a curve has a tangent vector of height one that does
not move the parameter. -/
theorem exists_vertical_tangent (σ : PBordSimplex 0 1 3 k l) {x : Total 0 3 l} (hx : x ∈ σ.M)
    {j : Fin (k 2 + 1)} (h₁ : (σ.I 2).a j x.2.2 ≤ x.2.1 2)
    (h₂ : x.2.1 2 ≤ (σ.I 2).b j x.2.2) :
    ∃ v : Fin 3 → ℝ, v 2 = 1 ∧
      ((0, v, 0) : Ambient 0 3 l) ∈ tangentSpace (Total.toAmbient '' σ.M) x.toAmbient := by
  obtain ⟨e, he, hpe⟩ := exists_mem_tangentSpace (σ.cut_submersive 2 j x hx h₁ h₂)
    (w := ((fun _ => 1), 0)) ⟨trivial, zero_mem _⟩
  refine ⟨e.2.1, congrFun (congrArg Prod.fst hpe) ⟨2, le_rfl⟩, ?_⟩
  have h2 : e.2.2 = 0 := congrArg Prod.snd hpe
  have h1 : e.1 = 0 := Subsingleton.elim _ _
  rwa [← h1, ← h2]

end HigherFusion
