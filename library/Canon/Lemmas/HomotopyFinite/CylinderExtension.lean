/-
Maps of cylinders over retracts of grid complexes into aspherical spaces.
-/
import Canon.Lemmas.HomotopyFinite.AsphericalExtension
import Mathlib.Topology.Homotopy.Product

/-!
# Cylinders over a retract of a grid complex

Let `M` be a retract of the points of a grid complex and `X` a space whose fundamental groupoid
is identified with a group by a path transport `U` and whose higher homotopy groups vanish.  A
map on `M × ∂I^d` along which `U` pulls back, side by side, to a gauge transform of a path
transport of `M` extends to `M × I^d` with the same property.

## Main results

* `HomotopyFinite.pullTransport`: the pull-back of a path transport along a map between spaces
  of any universes.
* `HomotopyFinite.toFun_map_eq_of_simplyConnected_snd`: the pull-back along a map of a product
  with a simply connected factor is a gauge transform of the pull-back along a slice.
* `HomotopyFinite.exists_extension_cylinder`: the extension.
-/

open Set Topology
open scoped unitInterval

noncomputable section

universe u v w z

namespace HomotopyFinite

variable {X : Type v} [TopologicalSpace X] {G : Type w} [Group G]

/-- The pull-back of a path transport along a continuous map, for spaces of any universes. -/
def pullTransport {Y : Type u} [TopologicalSpace Y] (U : PathTransport X G) (f : C(Y, X)) :
    PathTransport Y G where
  toFun γ := U.toFun (γ.map f.continuous)
  map_trans γ γ' := by rw [Path.map_trans, U.map_trans]
  map_homotopic hγ := U.map_homotopic (hγ.map f)

/-- The pull-back on a path. -/
theorem pullTransport_toFun {Y : Type u} [TopologicalSpace Y] (U : PathTransport X G)
    (f : C(Y, X)) {a b : Y} (γ : Path a b) :
    (pullTransport U f).toFun γ = U.toFun (γ.map f.continuous) :=
  rfl

/-- The pull-back along a map of a product with a simply connected factor is the pull-back along
the slice at `o`, changed by the transports along chosen paths from `o` in that factor. -/
theorem toFun_map_eq_of_simplyConnected_snd {M : Type u} [TopologicalSpace M] {D : Type z}
    [TopologicalSpace D] [SimplyConnectedSpace D] (U : PathTransport X G) (F : C(M × D, X))
    (o : D) (ρ : ∀ v, Path o v) {a b : M × D} (p : Path a b) :
    U.toFun (p.map F.continuous) =
      (U.toFun (((Path.refl a.1).prod (ρ a.2)).map F.continuous))⁻¹ *
        U.toFun (((p.map continuous_fst).prod (Path.refl o)).map F.continuous) *
          U.toFun (((Path.refl b.1).prod (ρ b.2)).map F.continuous) := by
  let τ := pullTransport U F
  have h : ((Path.refl a.1).prod (ρ a.2)).trans p |>.Homotopic
      (((p.map continuous_fst).prod (Path.refl o)).trans ((Path.refl b.1).prod (ρ b.2))) := by
    let P := ((Path.refl a.1).prod (ρ a.2)).trans p
    let Q := ((p.map continuous_fst).prod (Path.refl o)).trans ((Path.refl b.1).prod (ρ b.2))
    have e₁ : (P.map continuous_fst).Homotopic (p.map continuous_fst) := by
      have : P.map continuous_fst = (Path.refl a.1).trans (p.map continuous_fst) := by
        ext t
        simp only [P, Path.map_coe, Function.comp_apply, Path.trans_apply]
        split_ifs <;> rfl
      rw [this]
      exact ⟨Path.Homotopy.reflTrans _⟩
    have e₂ : (Q.map continuous_fst).Homotopic (p.map continuous_fst) := by
      have : Q.map continuous_fst = (p.map continuous_fst).trans (Path.refl b.1) := by
        ext t
        simp only [Q, Path.map_coe, Function.comp_apply, Path.trans_apply]
        split_ifs <;> rfl
      rw [this]
      exact ⟨Path.Homotopy.transRefl _⟩
    have hP : P = (P.map continuous_fst).prod (P.map continuous_snd) := by ext t <;> rfl
    have hQ : Q = (Q.map continuous_fst).prod (Q.map continuous_snd) := by ext t <;> rfl
    change P.Homotopic Q
    rw [hP, hQ]
    obtain ⟨H₁⟩ := e₁.trans e₂.symm
    obtain ⟨H₂⟩ := SimplyConnectedSpace.paths_homotopic (P.map continuous_snd)
      (Q.map continuous_snd)
    exact ⟨Path.Homotopic.prodHomotopy H₁ H₂⟩
  have h' := τ.map_homotopic h
  rw [τ.map_trans, τ.map_trans] at h'
  change U.toFun _ * U.toFun _ = U.toFun _ * U.toFun _ at h'
  rw [mul_assoc, ← h', inv_mul_cancel_left]

section Cylinder

variable {ι : Type u} [DecidableEq ι] {K : Finset (GridCell ι)} {M : Type z} [TopologicalSpace M]

/-- **Extension over a cylinder.**  Let `M` be a retract of the points of a grid complex, let `U`
take every value on the paths between two points of `X` and separate their homotopy classes, and
let the homotopy groups of `X` in degrees at least two vanish.  A map on `M × ∂I^d` that carries
`U`, along the paths inside each side, to the gauge transform by `g` of a path transport `τ` of
`M` extends to `M × I^d`, with `g`, so that this holds along all paths. -/
theorem exists_extension_cylinder {U : PathTransport X G}
    (hsurj : ∀ (x y : X) (a : G), ∃ γ : Path x y, U.toFun γ = a)
    (hinj : ∀ ⦃x y : X⦄ (γ γ' : Path x y), U.toFun γ = U.toFun γ' → γ.Homotopic γ')
    (hπ : ∀ (x : X) (k : ℕ), 2 ≤ k → Subsingleton (HomotopyGroup (Fin k) X x)) [Nonempty X]
    (hK : IsComplex K) (e : C(M, support K)) (r : C(support K, M)) (hre : ∀ m, r (e m) = m)
    (d : ℕ) (τ : PathTransport M G) (F : C(M × Cube.boundary (Fin d), X))
    (g : M × Cube.boundary (Fin d) → G)
    (hag : ∀ (i : Fin d) (s : I), s = 0 ∨ s = 1 → ∀ {a b : M × Cube.boundary (Fin d)}
      (p : Path a b), (∀ t, (p t).2.1 i = s) →
        U.toFun (p.map F.continuous) = (g a)⁻¹ * τ.toFun (p.map continuous_fst) * g b) :
    ∃ (F' : C(M × (I^(Fin d)), X)) (g' : M × (I^(Fin d)) → G),
      (∀ m (v : Cube.boundary (Fin d)), F' (m, v) = F (m, v)) ∧
      (∀ m (v : Cube.boundary (Fin d)), g' (m, v) = g (m, v)) ∧
      ∀ {a b : M × (I^(Fin d))} (p : Path a b),
        U.toFun (p.map F'.continuous) = (g' a)⁻¹ * τ.toFun (p.map continuous_fst) * g' b := by
  classical
  let u : GridCell (Fin d) := unitCell (Fin d)
  let Kd : Finset (GridCell (ι ⊕ Fin d)) := (K ×ˢ faces u).image fun q => q.1.prod q.2
  let Ld : Finset (GridCell (ι ⊕ Fin d)) := (K ×ˢ properFaces u).image fun q => q.1.prod q.2
  have hKd : IsComplex Kd := hK.image_prod (isComplex_faces u)
  have hLd : IsComplex Ld := hK.image_prod (isComplex_properFaces u)
  have hLK : Ld ⊆ Kd :=
    Finset.image_subset_image (Finset.product_subset_product_right (Finset.erase_subset _ _))
  have hmemK : ∀ {y}, y ∈ support Kd ↔
      y ∘ Sum.inl ∈ support K ∧ ∀ i, y (Sum.inr i) ∈ Icc (0 : ℝ) 1 := fun {y} => by
    rw [mem_support_image_prod, support_faces, mem_carrier_unitCell]
    rfl
  have hmemL : ∀ {y}, y ∈ support Ld ↔ y ∘ Sum.inl ∈ support K ∧
      ((∀ i, y (Sum.inr i) ∈ Icc (0 : ℝ) 1) ∧ ∃ i, y (Sum.inr i) = 0 ∨ y (Sum.inr i) = 1) :=
    fun {y} => by
      rw [mem_support_image_prod, support_properFaces, mem_boundary_unitCell]
      rfl
  -- the coordinates of `M × I^d` in the complex
  let toK : C(support Kd, M × (I^(Fin d))) :=
    ⟨fun y => (r ⟨fun i => y.1 (Sum.inl i), (hmemK.1 y.2).1⟩,
      fun i => ⟨y.1 (Sum.inr i), (hmemK.1 y.2).2 i⟩), by
      refine (r.continuous.comp (Continuous.subtype_mk ?_ _)).prodMk
        (continuous_pi fun i => Continuous.subtype_mk ?_ _)
      · exact continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val
      · exact (continuous_apply _).comp continuous_subtype_val⟩
  let toL : C(support Ld, M × Cube.boundary (Fin d)) :=
    ⟨fun y => (r ⟨fun i => y.1 (Sum.inl i), (hmemL.1 y.2).1⟩,
      ⟨fun i => ⟨y.1 (Sum.inr i), (hmemL.1 y.2).2.1 i⟩, by
        obtain ⟨i, hi⟩ := (hmemL.1 y.2).2.2
        exact ⟨i, hi.imp (fun h => Subtype.ext h) fun h => Subtype.ext h⟩⟩), by
      refine (r.continuous.comp (Continuous.subtype_mk ?_ _)).prodMk (Continuous.subtype_mk
        (continuous_pi fun i => Continuous.subtype_mk ?_ _) _)
      · exact continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val
      · exact (continuous_apply _).comp continuous_subtype_val⟩
  let τK : PathTransport (support Kd) G := pullTransport τ (ContinuousMap.fst.comp toK)
  let f₀ : (ι ⊕ Fin d → ℝ) → X := fun y =>
    if hy : y ∈ support Ld then F (toL ⟨y, hy⟩) else Classical.arbitrary X
  let g₀ : (ι ⊕ Fin d → ℝ) → G := fun y => if hy : y ∈ support Ld then g (toL ⟨y, hy⟩) else 1
  have hf₀ : ContinuousOn f₀ (support Ld) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (F.continuous.comp toL.continuous).congr fun y => ?_
    simp only [Set.domRestrict_apply, f₀, dif_pos y.2, Function.comp_apply]
  have hag₀ : AgreesOn U τK f₀ g₀ (support Ld) := by
    refine agreesOn_support_of_forall_cell (support_mono hLK) hf₀ fun c hc => ?_
    obtain ⟨⟨c₁, c₂⟩, hc₁₂, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨hc₁, hc₂⟩ := Finset.mem_product.1 hc₁₂
    -- a proper face lies in a side
    obtain ⟨hc₂ne, hc₂u⟩ := Finset.mem_erase.1 hc₂
    obtain ⟨i, hi⟩ : ∃ i, i ∉ c₂.free := by
      by_contra h
      push Not at h
      refine hc₂ne (GridCell.ext (funext fun i => ?_) (Finset.eq_univ_iff_forall.2 h))
      have := GridCell.carrier_subset_iff.1 (mem_faces.1 hc₂u) i
      simp [u, unitCell, GridCell.top, h i] at this ⊢
      omega
    have hk : c₂.corner i = 0 ∨ c₂.corner i = 1 := by
      have := GridCell.carrier_subset_iff.1 (mem_faces.1 hc₂u) i
      simp [u, unitCell, GridCell.top, hi] at this
      omega
    obtain ⟨s, hs, hsv⟩ : ∃ s : I, (s = 0 ∨ s = 1) ∧ (s : ℝ) = c₂.corner i := by
      rcases hk with h | h
      exacts [⟨0, .inl rfl, by simp [h]⟩, ⟨1, .inr rfl, by simp [h]⟩]
    intro a b p hp q hq
    have hpL : ∀ t, (p t : ι ⊕ Fin d → ℝ) ∈ support Ld := fun t =>
      carrier_subset_support hc (hp t)
    have ha : (a : ι ⊕ Fin d → ℝ) ∈ support Ld := by simpa using hpL 0
    have hb : (b : ι ⊕ Fin d → ℝ) ∈ support Ld := by simpa using hpL 1
    let p' : Path (toL ⟨_, ha⟩) (toL ⟨_, hb⟩) :=
      { toFun := fun t => toL ⟨_, hpL t⟩
        continuous_toFun := toL.continuous.comp
          ((continuous_subtype_val.comp p.continuous).subtype_mk _)
        source' := congrArg toL (Subtype.ext (by simp))
        target' := congrArg toL (Subtype.ext (by simp)) }
    have hside : ∀ t, (p' t).2.1 i = s := fun t => Subtype.ext (by
      have h2 := GridCell.mem_carrier.1 (GridCell.mem_carrier_prod.1 (hp t)).2 i
      rw [GridCell.top_of_notMem hi] at h2
      exact (le_antisymm h2.2 h2.1).trans hsv.symm)
    have key := hag i s hs p' hside
    have hga : g₀ a = g (toL ⟨_, ha⟩) := dif_pos ha
    have hgb : g₀ b = g (toL ⟨_, hb⟩) := dif_pos hb
    rw [hga, hgb, U.toFun_congr q (p'.map F.continuous) fun t => (hq t).trans (dif_pos (hpL t)),
      key]
    congr 2
  obtain ⟨f', g', hf', hag', hfL, hgL⟩ := exists_extension hsurj hinj hπ hLd hKd hLK subset_rfl
    f₀ g₀ hf₀ hag₀
  -- back to `M × I^d`
  let E : C(M × (I^(Fin d)), ι ⊕ Fin d → ℝ) :=
    ⟨fun y => Sum.elim (e y.1 : ι → ℝ) fun i => (y.2 i : ℝ), continuous_pi fun j => by
      cases j with
      | inl i => exact (continuous_apply i).comp (continuous_subtype_val.comp
          (e.continuous.comp continuous_fst))
      | inr i => exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)⟩
  have hE : ∀ y, E y ∈ support Kd := fun y => hmemK.2 ⟨(e y.1).2, fun i => (y.2 i).2⟩
  have hEL : ∀ m (v : Cube.boundary (Fin d)), E (m, v) ∈ support Ld := fun m v =>
    hmemL.2 ⟨(e m).2, fun i => (v.1 i).2, v.2.imp fun i hi => hi.imp
      (fun h => by simp [E, h]) fun h => by simp [E, h]⟩
  have hLL : ∀ m (v : Cube.boundary (Fin d)), toL ⟨E (m, v), hEL m v⟩ = (m, v) := fun m v =>
    Prod.ext (hre m) rfl
  refine ⟨⟨fun y => f' (E y), hf'.comp_continuous E.continuous hE⟩, fun y => g' (E y),
    fun m v => ?_, fun m v => ?_, fun {a b} p => ?_⟩
  · refine (hfL (hEL m v)).trans ?_
    simp only [f₀, dif_pos (hEL m v), hLL]
  · refine (hgL (hEL m v)).trans ?_
    simp only [g₀, dif_pos (hEL m v), hLL]
  · let E' : C(M × (I^(Fin d)), support Kd) := ⟨fun y => ⟨E y, hE y⟩, E.continuous.subtype_mk _⟩
    rw [hag' (p.map E'.continuous) (fun t => hE _) _ fun t => rfl]
    congr 2
    exact τ.toFun_congr _ _ fun t => hre (p t).1

end Cylinder

end HomotopyFinite
