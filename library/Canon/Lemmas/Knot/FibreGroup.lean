/-
The fundamental group of the fibre of a fibred knot; a Seifert surface that is not a fibre
surface; a knot of real projective space that is not fibred.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Knot.Fibred
import Canon.Lemmas.Knot.UnknotGroup
import Canon.Lemmas.FundamentalGroup.GreatCircleLoops
import Canon.Lemmas.Knot.SeifertSphere
import Canon.Lemmas.Knot.SeifertDisc
import Canon.Lemmas.Topology.CircleBundleFibre
import Canon.Lemmas.Knot.SeifertBoundary
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.Manifold3.ProjectiveSpace
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.Surface.DiscClassification
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.OpenQuotient

/-!
# The fundamental group of the fibre of a fibred knot

For a fibration `p : M \ K → S¹` of the complement of a knot `K` by Seifert surfaces
(`Knot.IsFibration`), the homotopy exact sequence starts with `1 → π₁(fibre) → π₁(M \ K)`, and
the fibres are connected.  So the part `F \ K` of a fibre surface `F` of `K` is injective on
fundamental groups in the complement of the knot, and when the group of the knot is cyclic the
fibres are simply connected.  A Seifert surface in which the loops off the knot are contractible
is a disc (`Knot.IsSeifertSurface.isOfType_zero_of_forall_homotopic_refl`, in
`Canon.Lemmas.Knot.SeifertBoundary`), so a fibred knot with cyclic group bounds a disc.

Two consequences are drawn.  The unknot of the 3-sphere has infinite cyclic group, so all its
fibre surfaces are discs, and the torus with one hole `Knot.handleSurface` that it spans is a
Seifert surface which is not a fibre surface.  In real projective three-space, the quotient of
the unit quaternions by `{1, -1}`, the image of a great circle is a knot
(`Knot.projectiveLine`) whose complement is a circle up to homotopy, so its group is cyclic; it
bounds no disc, because run once it lifts to half a great circle; hence it is not fibred.

## Main results

* `Knot.IsFibration.isPreconnected_fibre`: the fibres of a fibration of a knot complement are
  connected.
* `Knot.IsFibreSurface.injective_fundamentalGroup_map_inclusion`: for a fibre surface `F` of
  `K`, the homomorphism `π₁(F \ K) → π₁(M \ K)` is injective.
* `Knot.IsFibration.subsingleton_fundamentalGroup_fibre`: if the group of the knot is cyclic,
  the fibres have trivial fundamental group.
* `Knot.IsFibreSurface.isOfType_zero_of_isCyclic`: a fibre surface of a knot with cyclic group
  is a disc.
* `Knot.IsFibred.coarseEquivalent_unknot_toSphere_of_isCyclic`: a fibred knot of the 3-sphere
  with cyclic group is carried onto the unknot by a homeomorphism of the sphere.
* `Knot.IsFibreSurface.isOfType_zero_unknot`: every fibre surface of the unknot of the 3-sphere
  is a disc.
* `Knot.not_isFibreSurface_unknot_toSphere_handleSurface`: the Seifert surface of genus one
  `Knot.stereoInv '' Knot.handleSurface` of the unknot of the 3-sphere is not a fibre surface.
* `Knot.not_isSeifertSurface_projectiveLine_disc`: the projective line of real projective
  three-space bounds no disc.
* `Knot.not_isFibred_projectiveLine`: the projective line is not fibred.

This file contains lemmas only; its definitions are the knot `Knot.projectiveLine` and the
auxiliary maps used to study its complement.
-/

open Set Metric Topology
open scoped Manifold ContDiff Quaternion unitInterval

/-! ### Auxiliary facts on quotients, coverings, the circle and the disc -/

noncomputable section

/-- **Descent of a deformation retraction to quotients.**  Let `π : Y → X` be a continuous open
surjection and `q : C → C'` a quotient map.  Let `f : Y → C` have a section `g` and let `D` be a
homotopy from `g ∘ f` to the identity of `Y`.  If `q ∘ f`, `π ∘ g` and `π ∘ D` are compatible
with the identifications made by `π` and `q`, then `X` is homotopy equivalent to `C'`. -/
theorem ContinuousMap.HomotopyEquiv.nonempty_of_quotient {Y X C C' : Type*} [TopologicalSpace Y]
    [TopologicalSpace X] [TopologicalSpace C] [TopologicalSpace C'] {π : Y → X}
    (hπ : Continuous π) (hπo : IsOpenMap π) (hπs : Function.Surjective π) {q : C → C'}
    (hq : IsQuotientMap q) (f : C(Y, C)) (g : C(C, Y)) (D : C(I × Y, Y))
    (hD0 : ∀ y, D (0, y) = g (f y)) (hD1 : ∀ y, D (1, y) = y) (hfg : ∀ v, f (g v) = v)
    (hf : ∀ y y', π y = π y' → q (f y) = q (f y'))
    (hg : ∀ v v', q v = q v' → π (g v) = π (g v'))
    (hD : ∀ s y y', π y = π y' → π (D (s, y)) = π (D (s, y'))) :
    Nonempty (ContinuousMap.HomotopyEquiv X C') := by
  have hπq : IsQuotientMap π := hπo.isQuotientMap hπ hπs
  set ρ : X → C' := fun P => q (f (Function.surjInv hπs P)) with hρ
  have hρπ : ∀ y, ρ (π y) = q (f y) := fun y => hf _ _ (Function.surjInv_eq hπs (π y))
  have hρc : Continuous ρ := hπq.continuous_iff.2
    ((hq.continuous.comp f.continuous).congr fun y => (hρπ y).symm)
  set j : C' → X := fun v => π (g (Function.surjInv hq.surjective v)) with hj
  have hjq : ∀ v, j (q v) = π (g v) := fun v => hg _ _ (Function.surjInv_eq hq.surjective (q v))
  have hjc : Continuous j := hq.continuous_iff.2
    ((hπ.comp g.continuous).congr fun v => (hjq v).symm)
  set H : I × X → X := fun p => π (D (p.1, Function.surjInv hπs p.2)) with hH
  have hHπ : ∀ s y, H (s, π y) = π (D (s, y)) := fun s y =>
    hD s _ _ (Function.surjInv_eq hπs (π y))
  have hprod : IsQuotientMap (Prod.map (id : I → I) π) :=
    (IsOpenMap.id.prodMap hπo).isQuotientMap (continuous_id.prodMap hπ)
      (Function.surjective_id.prodMap hπs)
  have hHc : Continuous H := hprod.continuous_iff.2
    ((hπ.comp D.continuous).congr fun p => (hHπ p.1 p.2).symm)
  refine ⟨{ toFun := ⟨ρ, hρc⟩, invFun := ⟨j, hjc⟩, left_inv := ⟨?_⟩, right_inv := ?_ }⟩
  · refine ⟨⟨H, hHc⟩, fun P => ?_, fun P => ?_⟩
    · obtain ⟨y, rfl⟩ := hπs P
      show H (0, π y) = j (ρ (π y))
      rw [hHπ, hD0, hρπ, hjq]
    · obtain ⟨y, rfl⟩ := hπs P
      show H (1, π y) = π y
      rw [hHπ, hD1]
  · have h : (⟨ρ, hρc⟩ : C(X, C')).comp ⟨j, hjc⟩ = ContinuousMap.id C' := by
      ext v
      obtain ⟨w, rfl⟩ := hq.surjective v
      show ρ (j (q w)) = q w
      rw [hjq, hρπ, hfg]
    rw [h]

/-- A null-homotopic loop in the base of a covering map lifts to a loop: a path that lifts it
ends where it starts. -/
theorem IsCoveringMap.apply_one_eq_apply_zero_of_homotopic_refl {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] {p : E → X} (cov : IsCoveringMap p) {x : X}
    {γ : Path x x} (h : γ.Homotopic (Path.refl x)) (Γ : C(I, E)) (hΓ : ∀ t, p (Γ t) = γ t) :
    Γ 1 = Γ 0 := by
  have h₀ : γ.toContinuousMap 0 = p (Γ 0) := (hΓ 0).symm
  have h₁ : (Path.refl x).toContinuousMap 0 = p (Γ 0) := by
    rw [hΓ 0]; simp
  have e1 : Γ = cov.liftPath γ.toContinuousMap (Γ 0) h₀ :=
    (cov.eq_liftPath_iff' h₀).2 ⟨funext hΓ, rfl⟩
  have e2 : ContinuousMap.const I (Γ 0) = cov.liftPath (Path.refl x).toContinuousMap
      (Γ 0) h₁ :=
    (cov.eq_liftPath_iff' h₁).2 ⟨funext fun t => by simpa using h₁.symm, rfl⟩
  have h3 := cov.liftPath_apply_one_eq_of_homotopicRel h (Γ 0) h₀ h₁
  rw [← e1, ← e2] at h3
  exact h3

/-- Squaring is a quotient map of the circle onto itself. -/
theorem Circle.isQuotientMap_sq : IsQuotientMap fun v : Circle => v ^ 2 := by
  have hc : Continuous fun v : Circle => v ^ 2 := continuous_pow 2
  refine hc.isClosedMap.isQuotientMap hc fun u => ⟨Circle.exp (Complex.arg u / 2), ?_⟩
  show Circle.exp (Complex.arg u / 2) ^ 2 = u
  rw [sq, ← Circle.exp_add, add_halves, Circle.exp_arg]

/-- Two points of the circle with the same square are equal or opposite. -/
theorem Circle.eq_or_eq_neg_of_sq_eq {v v' : Circle} (h : v ^ 2 = v' ^ 2) : v' = v ∨ v' = -v := by
  have h1 : (v : ℂ) ^ 2 = (v' : ℂ) ^ 2 := by
    rw [← Circle.coe_pow, ← Circle.coe_pow, h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
  · exact Or.inl (Circle.ext h2.symm)
  · refine Or.inr (Circle.ext ?_)
    rw [Circle.coe_neg, h2, neg_neg]

namespace Surface

/-- A surface of genus zero with one boundary circle, a closed disc, is simply connected. -/
theorem IsOfType.simplyConnectedSpace {S : Type*} [TopologicalSpace S] (h : IsOfType S 0 1 0) :
    SimplyConnectedSpace S := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_closedBall
  have h1 : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-- In a surface of genus zero with one boundary circle every loop is null-homotopic, as a loop
of any space that contains the surface. -/
theorem IsOfType.homotopic_refl {M : Type*} [TopologicalSpace M] {F : Set M}
    (h : IsOfType F 0 1 0) {x : M} (γ : Path x x) (hγ : ∀ t, γ t ∈ F) :
    γ.Homotopic (Path.refl x) := by
  have := h.simplyConnectedSpace
  have hx : x ∈ F := by simpa using hγ 0
  let γ' : Path (⟨x, hx⟩ : F) ⟨x, hx⟩ :=
    { toFun := fun t => ⟨γ t, hγ t⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := by simp
      target' := by simp }
  have h2 : γ'.Homotopic (Path.refl _) := SimplyConnectedSpace.paths_homotopic _ _
  exact Path.Homotopic.of_forall_eq (fun t => rfl) (fun t => rfl)
    (h2.map ⟨Subtype.val, continuous_subtype_val⟩)

end Surface

namespace Sphere3

/-- The great circle `x₂ = x₃ = 0` is closed in the sphere. -/
theorem isClosed_greatCircle : IsClosed greatCircle := by
  have h2 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 2 := by fun_prop
  have h3 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 3 := by fun_prop
  exact (isClosed_eq h2 continuous_const).inter (isClosed_eq h3 continuous_const)

/-- The antipode of a point off the great circle lies off the great circle. -/
theorem neg_mem_compl_greatCircle {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∈ greatCircleᶜ) : -y ∈ greatCircleᶜ := by
  intro h
  apply hy
  have h' : (-y).1 2 = 0 ∧ (-y).1 3 = 0 := h
  simp only [coe_neg_sphere, PiLp.neg_apply, neg_eq_zero] at h'
  exact h'

/-- The square of the projection to the circle takes the same value at antipodal points. -/
theorem toCircle_sq_eq_of_neg {y y' : ↥(greatCircleᶜ)} (h : y'.1 = -y.1) :
    toCircle y' ^ 2 = toCircle y ^ 2 := by
  apply Circle.ext
  have h2 : y'.1.1 2 = -y.1.1 2 := by rw [h]; simp
  have h3 : y'.1.1 3 = -y.1.1 3 := by rw [h]; simp
  have e : ∀ x : ↥(greatCircleᶜ), ((toCircle x : Circle) : ℂ) =
      ((Real.sqrt (x.1.1 2 ^ 2 + x.1.1 3 ^ 2))⁻¹ : ℝ) * (⟨x.1.1 2, x.1.1 3⟩ : ℂ) := fun x => rfl
  rw [Circle.coe_pow, Circle.coe_pow, e, e, h2, h3, neg_sq, neg_sq]
  have h4 : (⟨-y.1.1 2, -y.1.1 3⟩ : ℂ) = -(⟨y.1.1 2, y.1.1 3⟩ : ℂ) := by
    apply Complex.ext <;> simp
  rw [h4]
  ring

/-- The inclusion of the circle carries opposite points to antipodal points. -/
theorem ofCircle_neg (v : Circle) : (ofCircle (-v)).1 = -(ofCircle v).1 := by
  apply Subtype.ext
  rw [coe_neg_sphere]
  show (!₂[0, 0, ((-v : Circle) : ℂ).re, ((-v : Circle) : ℂ).im] : EuclideanSpace ℝ (Fin 4)) =
    -!₂[0, 0, (v : ℂ).re, (v : ℂ).im]
  ext i
  fin_cases i <;> simp

/-- The deformation of the complement of the great circle commutes with the antipodal map. -/
theorem deformation_neg (s : ↥(Set.Icc (0 : ℝ) 1)) {y y' : ↥(greatCircleᶜ)} (h : y'.1 = -y.1) :
    (deformation (s, y')).1 = -(deformation (s, y)).1 := by
  apply Subtype.ext
  rw [coe_neg_sphere]
  show ‖segment s.1 y'‖⁻¹ • segment s.1 y' = -(‖segment s.1 y‖⁻¹ • segment s.1 y)
  have hc : ∀ i, y'.1.1 i = -y.1.1 i := fun i => by rw [h]; simp
  have hr : radius y' = radius y := by
    unfold radius
    rw [hc 2, hc 3, neg_sq, neg_sq]
  have hs : segment s.1 y' = -segment s.1 y := by
    ext i
    fin_cases i <;> simp [segment, stretch, hr, hc]
  rw [hs, norm_neg, smul_neg]

end Sphere3

namespace Quaternion

/-- The homeomorphism between the two three-spheres commutes with the antipodal maps. -/
theorem unitSphereHomeomorph_neg (x : sphere (0 : ℍ[ℝ]) 1) :
    unitSphereHomeomorph (-x) = -unitSphereHomeomorph x := by
  apply Subtype.ext
  rw [coe_unitSphereHomeomorph, coe_neg_sphere, coe_neg_sphere, coe_unitSphereHomeomorph, map_neg]

/-- The inverse homeomorphism between the two three-spheres commutes with the antipodal maps. -/
theorem unitSphereHomeomorph_symm_neg (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    unitSphereHomeomorph.symm (-y) = -unitSphereHomeomorph.symm y := by
  apply unitSphereHomeomorph.injective
  rw [unitSphereHomeomorph_neg, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- The coordinates of a point of the Euclidean three-sphere are the components of the
corresponding unit quaternion. -/
theorem unitSphereHomeomorph_symm_coord (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (y : EuclideanSpace ℝ (Fin 4)) = !₂[(unitSphereHomeomorph.symm y : ℍ[ℝ]).re,
      (unitSphereHomeomorph.symm y : ℍ[ℝ]).imI, (unitSphereHomeomorph.symm y : ℍ[ℝ]).imJ,
      (unitSphereHomeomorph.symm y : ℍ[ℝ]).imK] := by
  have h := coe_unitSphereHomeomorph (unitSphereHomeomorph.symm y)
  rw [Homeomorph.apply_symm_apply] at h
  exact h

end Quaternion

end

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Link (𝓡 3) M 1} {p : ↥(K.carrierᶜ) → Circle} {F : Set M}

/-- The fibres of a fibration of a knot complement are connected. -/
theorem IsFibration.isPreconnected_fibre (h : IsFibration K p) (z : Circle) :
    IsPreconnected (p ⁻¹' {z}) := by
  have h1 := (h.2 z).isPreconnected_diff
  rw [h.closure_fibre z, union_sdiff_right, (disjoint_image_fibre p z).sdiff_eq_left] at h1
  exact Topology.IsInducing.subtypeVal.isPreconnected_image.1 h1

/-- **The fibres of a fibred knot with cyclic group are simply connected.**  If the complement of
the knot `K` in a Hausdorff 3-manifold is path-connected with cyclic fundamental group, then
every fibre of a fibration of the complement by Seifert surfaces has trivial fundamental group:
the fundamental group of a fibre is the kernel of the map from the group of the knot to that of
the circle. -/
theorem IsFibration.subsingleton_fundamentalGroup_fibre [T2Space M]
    [PathConnectedSpace ↥(K.carrierᶜ)] (h : IsFibration K p) {z : Circle} (x₀ : p ⁻¹' {z})
    [IsCyclic (FundamentalGroup ↥(K.carrierᶜ) (x₀ : ↥(K.carrierᶜ)))] :
    Subsingleton (FundamentalGroup (p ⁻¹' {z}) x₀) := by
  have hM : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have hE : LocallyPathConnectedSpace ↥(K.carrierᶜ) :=
    K.isClosed_carrier.isOpen_compl.locallyPathConnectedSpace
  exact Bundle.subsingleton_fundamentalGroup_fiber h.1 x₀ (h.isPreconnected_fibre z)

/-- The part `F \ K` of a fibre surface `F` of the knot `K` is a fibre of a fibration of the
complement: every loop `γ` in `F \ K` is a loop `γ'` in that fibre, `γ` is null-homotopic in
`F \ K` as soon as `γ'` is null-homotopic in the fibre, and `γ'` is null-homotopic in the
complement of the knot as soon as `γ` is. -/
theorem IsFibreSurface.exists_fibre_loop (h : IsFibreSurface K F) :
    ∃ (p : ↥(K.carrierᶜ) → Circle) (z : Circle), IsFibration K p ∧
      ∀ {x : ↥(F \ K.carrier)} (γ : Path x x), ∃ (x' : ↥(p ⁻¹' {z})) (γ' : Path x' x'),
        (γ'.Homotopic (Path.refl x') → γ.Homotopic (Path.refl x)) ∧
          ((γ.map (continuous_inclusion (sdiff_subset_compl F K.carrier))).Homotopic
              (Path.refl _) →
            (γ'.map continuous_subtype_val).Homotopic (Path.refl (x' : ↥(K.carrierᶜ)))) := by
  obtain ⟨-, p, hp, z, hz⟩ := h
  refine ⟨p, z, hp, fun {x} γ => ?_⟩
  have hmem : ∀ y : ↥(F \ K.carrier), (⟨(y : M), y.2.2⟩ : ↥(K.carrierᶜ)) ∈ p ⁻¹' {z} := by
    intro y
    have hy : (y : M) ∈ Subtype.val '' (p ⁻¹' {z}) := hz.symm.subset y.2
    obtain ⟨w, hw, hwy⟩ := hy
    rwa [show (⟨(y : M), y.2.2⟩ : ↥(K.carrierᶜ)) = w from Subtype.ext hwy.symm]
  have hback : ∀ w : ↥(p ⁻¹' {z}), ((w : ↥(K.carrierᶜ)) : M) ∈ F \ K.carrier := fun w =>
    hz.subset (mem_image_of_mem Subtype.val w.2)
  have hcont : Continuous fun y : ↥(F \ K.carrier) =>
      (⟨⟨(y : M), y.2.2⟩, hmem y⟩ : ↥(p ⁻¹' {z})) :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _
  have hcont' : Continuous fun w : ↥(p ⁻¹' {z}) =>
      (⟨((w : ↥(K.carrierᶜ)) : M), hback w⟩ : ↥(F \ K.carrier)) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  refine ⟨⟨⟨(x : M), x.2.2⟩, hmem x⟩, γ.map hcont, fun h1 => ?_, fun h2 => h2⟩
  exact h1.map ⟨_, hcont'⟩

/-- **The fibre of a fibred knot is injective on fundamental groups**, at the level of loops: a
loop in the part `F \ K` of a fibre surface `F` of the knot `K` which is null-homotopic in the
complement of the knot is null-homotopic in `F \ K`. -/
theorem IsFibreSurface.homotopic_refl_of_map_inclusion (h : IsFibreSurface K F)
    {x : ↥(F \ K.carrier)} (γ : Path x x)
    (hγ : (γ.map (continuous_inclusion (sdiff_subset_compl F K.carrier))).Homotopic
      (Path.refl _)) :
    γ.Homotopic (Path.refl x) := by
  obtain ⟨p, z, hp, hloop⟩ := h.exists_fibre_loop
  obtain ⟨x', γ', h1, h2⟩ := hloop γ
  exact h1 (Bundle.homotopic_refl_of_map_val_homotopic_refl hp.1 γ' (h2 hγ))

/-- **The fibre of a fibred knot is injective on fundamental groups**: for a fibre surface `F`
of the knot `K`, the inclusion of `F \ K` into the complement of the knot induces an injective
homomorphism of fundamental groups.  This is the beginning `1 → π₁(F \ K) → π₁(M \ K)` of the
exact sequence of a fibred knot. -/
theorem IsFibreSurface.injective_fundamentalGroup_map_inclusion (h : IsFibreSurface K F)
    (x : ↥(F \ K.carrier)) :
    Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion (sdiff_subset_compl F K.carrier), continuous_inclusion _⟩ :
        C(↥(F \ K.carrier), ↥(K.carrierᶜ))) x) := by
  rw [injective_iff_map_eq_one]
  intro α hα
  induction α using Quotient.inductionOn with
  | _ γ => exact Quotient.sound (h.homotopic_refl_of_map_inclusion γ (Quotient.exact hα))

/-- **The fibre surfaces of a knot with cyclic group are simply connected off the knot**: if the
complement of the knot `K` in a Hausdorff 3-manifold is path-connected with cyclic fundamental
group and `F` is a fibre surface of `K`, then `F` without the knot has trivial fundamental
group. -/
theorem IsFibreSurface.subsingleton_fundamentalGroup_diff_of_isCyclic [T2Space M]
    [PathConnectedSpace ↥(K.carrierᶜ)]
    (hc : ∀ x : ↥(K.carrierᶜ), IsCyclic (FundamentalGroup ↥(K.carrierᶜ) x))
    (h : IsFibreSurface K F) (x : ↥(F \ K.carrier)) :
    Subsingleton (FundamentalGroup ↥(F \ K.carrier) x) := by
  obtain ⟨p, z, hp, hloop⟩ := h.exists_fibre_loop
  suffices h1 : ∀ α : FundamentalGroup ↥(F \ K.carrier) x, α = 1 from
    ⟨fun α β => (h1 α).trans (h1 β).symm⟩
  intro α
  induction α using Quotient.inductionOn with
  | _ γ =>
    obtain ⟨x', γ', h1, -⟩ := hloop γ
    have := hc (x' : ↥(K.carrierᶜ))
    have := hp.subsingleton_fundamentalGroup_fibre x'
    exact Quotient.sound (h1 (Quotient.exact (Subsingleton.elim
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) 1)))

/-- **A fibred knot with cyclic group bounds a disc**: if the complement of the knot `K` in a
Hausdorff 3-manifold is path-connected with cyclic fundamental group, then every fibre surface
of `K` is a disc, a surface of genus zero with one boundary circle. -/
theorem IsFibreSurface.isOfType_zero_of_isCyclic [T2Space M] [PathConnectedSpace ↥(K.carrierᶜ)]
    (hc : ∀ x : ↥(K.carrierᶜ), IsCyclic (FundamentalGroup ↥(K.carrierᶜ) x))
    (h : IsFibreSurface K F) : Surface.IsOfType F 0 1 0 := by
  refine h.isSeifertSurface.isOfType_zero_of_forall_homotopic_refl fun x γ hγ => ?_
  let γ' : Path (⟨x, x.2, by simpa using hγ 0⟩ : ↥(F \ K.carrier))
      ⟨x, x.2, by simpa using hγ 0⟩ :=
    { toFun := fun t => ⟨γ t, (γ t).2, hγ t⟩
      continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
      source' := by simp
      target' := by simp }
  have := h.subsingleton_fundamentalGroup_diff_of_isCyclic hc ⟨x, x.2, by simpa using hγ 0⟩
  have h2 : γ'.Homotopic (Path.refl _) := Quotient.exact (Subsingleton.elim
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) 1)
  exact Path.Homotopic.of_forall_eq (fun t => rfl) (fun t => rfl)
    (h2.map ⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩)

/-- **A fibred knot of the 3-sphere with cyclic group is the unknot**: if the complement of a
fibred knot of the 3-sphere is path-connected with cyclic fundamental group, then a
homeomorphism of the sphere carries the knot onto the unknot. -/
theorem IsFibred.coarseEquivalent_unknot_toSphere_of_isCyclic
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    [PathConnectedSpace ↥(K.carrierᶜ)]
    (hc : ∀ x : ↥(K.carrierᶜ), IsCyclic (FundamentalGroup ↥(K.carrierᶜ) x))
    (h : IsFibred K) : CoarseEquivalent K.carrier unknot.toSphere.carrier := by
  obtain ⟨F, hF⟩ := isFibred_iff_exists_isFibreSurface.1 h
  exact hF.isSeifertSurface.coarseEquivalent_unknot_toSphere (hF.isOfType_zero_of_isCyclic hc)

/-- Every fibre of a fibration of the complement of the unknot of the 3-sphere has trivial
fundamental group: the group of the unknot is infinite cyclic. -/
theorem IsFibration.subsingleton_fundamentalGroup_fibre_unknot
    {p : ↥(unknot.toSphere.carrierᶜ) → Circle} (h : IsFibration unknot.toSphere p) {z : Circle}
    (x₀ : p ⁻¹' {z}) : Subsingleton (FundamentalGroup (p ⁻¹' {z}) x₀) := by
  have : PathConnectedSpace ↥(unknot.toSphere.carrierᶜ) :=
    Sphere3.pathConnectedSpace_compl carrier_unknot_toSphere_eq_greatCircle
  have : IsCyclic (FundamentalGroup ↥(unknot.toSphere.carrierᶜ)
      (x₀ : ↥(unknot.toSphere.carrierᶜ))) :=
    isCyclic_of_surjective (unknotGroupEquiv _).symm (unknotGroupEquiv _).symm.surjective
  exact h.subsingleton_fundamentalGroup_fibre x₀

/-- The group of the unknot of the 3-sphere is cyclic, at every base point. -/
theorem isCyclic_fundamentalGroup_compl_unknot_toSphere (x : ↥(unknot.toSphere.carrierᶜ)) :
    IsCyclic (FundamentalGroup ↥(unknot.toSphere.carrierᶜ) x) :=
  isCyclic_of_surjective (unknotGroupEquiv x).symm (unknotGroupEquiv x).symm.surjective

/-- **The fibre surfaces of the unknot are simply connected off the knot**: if `F` is a fibre
surface of the unknot of the 3-sphere, then `F` without the knot has trivial fundamental
group. -/
theorem IsFibreSurface.subsingleton_fundamentalGroup_diff_unknot
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsFibreSurface unknot.toSphere F)
    (x : ↥(F \ unknot.toSphere.carrier)) :
    Subsingleton (FundamentalGroup ↥(F \ unknot.toSphere.carrier) x) := by
  have : PathConnectedSpace ↥(unknot.toSphere.carrierᶜ) :=
    Sphere3.pathConnectedSpace_compl carrier_unknot_toSphere_eq_greatCircle
  exact h.subsingleton_fundamentalGroup_diff_of_isCyclic
    isCyclic_fundamentalGroup_compl_unknot_toSphere x

/-- **Every fibre surface of the unknot is a disc**: a fibre surface of the unknot of the
3-sphere is a surface of genus zero with one boundary circle. -/
theorem IsFibreSurface.isOfType_zero_unknot
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsFibreSurface unknot.toSphere F) :
    Surface.IsOfType F 0 1 0 := by
  have : PathConnectedSpace ↥(unknot.toSphere.carrierᶜ) :=
    Sphere3.pathConnectedSpace_compl carrier_unknot_toSphere_eq_greatCircle
  exact h.isOfType_zero_of_isCyclic isCyclic_fundamentalGroup_compl_unknot_toSphere

/-! ### The torus with one hole spanned by the unknot is not a fibre surface -/

/-- The complex function `√8 (1 - y₃ + y₂) + i y₀` on `ℝ⁴`.  At the image of a point `q` of `ℝ³`
under the inverse stereographic projection it is a positive multiple of `√8 (1 + q₂) + i q₀`,
which does not vanish on the torus `handleFun = 0` and winds once around the origin along its
inner equator. -/
noncomputable def handleCoord (y : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ((√8 * (1 - y 3 + y 2) : ℝ) : ℂ) + ((y 0 : ℝ) : ℂ) * Complex.I

/-- The function `handleCoord` is continuous. -/
theorem continuous_handleCoord : Continuous handleCoord := by
  have h : ∀ i : Fin 4, Continuous fun y : EuclideanSpace ℝ (Fin 4) => y i := fun i =>
    (EuclideanSpace.proj i).continuous
  have h0 := h 0
  have h2 := h 2
  have h3 := h 3
  unfold handleCoord
  fun_prop

/-- The real part of `handleCoord`. -/
theorem handleCoord_re (y : EuclideanSpace ℝ (Fin 4)) :
    (handleCoord y).re = √8 * (1 - y 3 + y 2) := by
  simp [handleCoord]

/-- The imaginary part of `handleCoord`. -/
theorem handleCoord_im (y : EuclideanSpace ℝ (Fin 4)) : (handleCoord y).im = y 0 := by
  simp [handleCoord]

/-- The function `handleCoord` at the image of a point `q` of `ℝ³` in the 3-sphere. -/
theorem handleCoord_stereoInv (q : EuclideanSpace ℝ (Fin 3)) :
    handleCoord (stereoInv q : EuclideanSpace ℝ (Fin 4)) =
      ((2 / (‖q‖ ^ 2 + 1) : ℝ) : ℂ) *
        (((√8 * (1 + q 2) : ℝ) : ℂ) + ((q 0 : ℝ) : ℂ) * Complex.I) := by
  have hpos : (0 : ℝ) < ‖q‖ ^ 2 + 1 := by positivity
  have h0 : (stereoInv q : EuclideanSpace ℝ (Fin 4)) 0 = 2 * q 0 / (‖q‖ ^ 2 + 1) := by
    rw [stereoInv_apply]
    rfl
  have h2 : (stereoInv q : EuclideanSpace ℝ (Fin 4)) 2 = 2 * q 2 / (‖q‖ ^ 2 + 1) := by
    rw [stereoInv_apply]
    rfl
  have h3 : (stereoInv q : EuclideanSpace ℝ (Fin 4)) 3 = (‖q‖ ^ 2 - 1) / (‖q‖ ^ 2 + 1) := by
    rw [stereoInv_apply]
    rfl
  apply Complex.ext
  · rw [handleCoord_re, h2, h3, Complex.re_ofReal_mul]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    field_simp
    ring
  · rw [handleCoord_im, h0, Complex.im_ofReal_mul]
    simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
    field_simp

/-- The function `handleCoord` does not vanish on the image of the handle surface. -/
theorem handleCoord_stereoInv_ne_zero {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ handleSurface) :
    handleCoord (stereoInv q : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
  have hpos : (0 : ℝ) < ‖q‖ ^ 2 + 1 := by positivity
  rw [handleCoord_stereoInv]
  refine mul_ne_zero (by exact_mod_cast (div_pos two_pos hpos).ne') fun h0 => ?_
  have hre : √8 * (1 + q 2) = 0 := by simpa using congrArg Complex.re h0
  have him : q 0 = 0 := by simpa using congrArg Complex.im h0
  have h8 : √8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hs : 8 * (1 + q 2) ^ 2 + q 0 ^ 2 = 0 := by
    have h1 : (√8 * (1 + q 2)) ^ 2 = 0 := by rw [hre]; ring
    rw [mul_pow, h8] at h1
    rw [him]
    linarith
  have hf := hq.1
  unfold handleFun at hf
  rw [hs] at hf
  nlinarith [sq_nonneg (q 1), sq_nonneg (q 0)]

/-- The inner equator `θ ↦ (sin θ, 0, cos θ / √8 - 1)` of the torus `handleFun = 0`: a closed
curve on the handle surface that runs once around the handle, below the plane of the unknot. -/
noncomputable def handleLoop (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin θ, 0, Real.cos θ / √8 - 1]

/-- The inner equator is a continuous curve. -/
theorem continuous_handleLoop : Continuous handleLoop := by
  unfold handleLoop
  fun_prop

/-- The inner equator lies on the torus `handleFun = 0`, below the plane of the unknot. -/
theorem handleFun_handleLoop (θ : ℝ) : handleFun (handleLoop θ) = 0 ∧ handleLoop θ 2 < 0 := by
  have h8 : √8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have h8' : (0 : ℝ) < √8 := Real.sqrt_pos.2 (by norm_num)
  have h1 : (1 : ℝ) < √8 := by nlinarith
  have e0 : handleLoop θ 0 = Real.sin θ := rfl
  have e1 : handleLoop θ 1 = 0 := rfl
  have e2 : handleLoop θ 2 = Real.cos θ / √8 - 1 := rfl
  refine ⟨?_, ?_⟩
  · have h2 : 8 * (Real.cos θ / √8) ^ 2 = Real.cos θ ^ 2 := by
      rw [div_pow, h8]
      ring
    have h3 := Real.sin_sq_add_cos_sq θ
    unfold handleFun
    rw [e0, e1, e2, add_sub_cancel, h2]
    have h4 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by linarith
    rw [h4]
    ring
  · rw [e2, sub_neg, div_lt_one h8']
    exact (Real.cos_le_one θ).trans_lt h1

/-- Along the image of the inner equator in the 3-sphere, `handleCoord` is a positive multiple of
`e^{iθ}`. -/
theorem handleCoord_stereoInv_handleLoop (θ : ℝ) :
    handleCoord (stereoInv (handleLoop θ) : EuclideanSpace ℝ (Fin 4)) =
      ((2 / (‖handleLoop θ‖ ^ 2 + 1) : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
  have h8' : (0 : ℝ) < √8 := Real.sqrt_pos.2 (by norm_num)
  have e0 : handleLoop θ 0 = Real.sin θ := rfl
  have e2 : handleLoop θ 2 = Real.cos θ / √8 - 1 := rfl
  have h1 : √8 * (1 + (Real.cos θ / √8 - 1)) = Real.cos θ := by
    field_simp
    ring
  rw [handleCoord_stereoInv, Complex.exp_mul_I, e0, e2, h1, Complex.ofReal_cos,
    Complex.ofReal_sin]

/-- **A Seifert surface which is not a fibre surface.**  The torus with one hole
`stereoInv '' handleSurface`, a Seifert surface of genus one of the unknot of the 3-sphere, is
not a fibre surface of the unknot: the fibres of a fibration of the unknot have trivial
fundamental group, while the inner equator of the torus is not contractible in the surface,
since the function `handleCoord` winds once around the origin along it. -/
theorem not_isFibreSurface_unknot_toSphere_handleSurface :
    ¬ IsFibreSurface unknot.toSphere (stereoInv '' handleSurface) := by
  rintro ⟨-, p, hp, z, hz⟩
  have hmem : ∀ w : ↥(p ⁻¹' {z}),
      ((w : ↥(unknot.toSphere.carrierᶜ)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
        stereoInv '' handleSurface := fun w =>
    (hz ▸ mem_image_of_mem Subtype.val w.2 :
      _ ∈ stereoInv '' handleSurface \ unknot.toSphere.carrier).1
  have hloop : ∀ θ : ℝ, ∃ w : ↥(p ⁻¹' {z}),
      ((w : ↥(unknot.toSphere.carrierᶜ)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        stereoInv (handleLoop θ) := fun θ => by
    have h1 : stereoInv (handleLoop θ) ∈
        stereoInv '' handleSurface \ unknot.toSphere.carrier := by
      refine ⟨mem_image_of_mem _ ⟨(handleFun_handleLoop θ).1, (handleFun_handleLoop θ).2.le⟩, ?_⟩
      rw [Link.carrier_toSphere]
      rintro ⟨q, hq, hqe⟩
      rw [stereoInv_injective hqe] at hq
      exact (handleFun_handleLoop θ).2.ne (mem_carrier_unknot_iff_handleFun.1 hq).2
    rw [← hz] at h1
    obtain ⟨w, hw, hw'⟩ := h1
    exact ⟨⟨w, hw⟩, hw'⟩
  choose c hc using hloop
  have hcc : Continuous c := by
    rw [Topology.IsInducing.subtypeVal.continuous_iff,
      Topology.IsInducing.subtypeVal.continuous_iff]
    have h1 : (Subtype.val ∘ Subtype.val ∘ c) = fun θ => stereoInv (handleLoop θ) := funext hc
    rw [h1]
    exact continuous_stereoInv.comp continuous_handleLoop
  have hper : c (2 * Real.pi) = c 0 := by
    apply Subtype.ext
    apply Subtype.ext
    rw [hc, hc]
    congr 1
    simp [handleLoop]
  let γ : Path (c 0) (c 0) :=
    { toFun := fun s => c (2 * Real.pi * s)
      continuous_toFun := hcc.comp (by fun_prop)
      source' := by simp
      target' := by simpa using hper }
  have htriv := hp.subsingleton_fundamentalGroup_fibre_unknot (c 0)
  -- the map to the circle
  let g : ↥(p ⁻¹' {z}) → ℂ := fun w =>
    handleCoord ((w : ↥(unknot.toSphere.carrierᶜ)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have hg : Continuous g := continuous_handleCoord.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
  have hg0 : ∀ w, g w ≠ 0 := fun w => by
    obtain ⟨q, hq, hqw⟩ := hmem w
    change handleCoord _ ≠ 0
    rw [← hqw]
    exact handleCoord_stereoInv_ne_zero hq
  have hgn : Continuous fun w => g w / (‖g w‖ : ℂ) :=
    hg.div (Complex.continuous_ofReal.comp hg.norm) fun w =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hg0 w))
  have hgc : ∀ w, g w / (‖g w‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun w => by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hg0 w))]
  let f : C(↥(p ⁻¹' {z}), Circle) := ⟨fun w => ⟨g w / ‖g w‖, hgc w⟩, hgn.subtype_mk hgc⟩
  have hf : ∀ θ : ℝ, f (c θ) = Circle.exp θ := fun θ => by
    apply Subtype.ext
    change g (c θ) / ‖g (c θ)‖ = _
    have h1 : g (c θ) =
        ((2 / (‖handleLoop θ‖ ^ 2 + 1) : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
      change handleCoord _ = _
      rw [hc, handleCoord_stereoInv_handleLoop]
    have hpos : (0 : ℝ) < 2 / (‖handleLoop θ‖ ^ 2 + 1) := by positivity
    have hne : ((2 / (‖handleLoop θ‖ ^ 2 + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
      Complex.norm_exp_ofReal_mul_I, mul_one, Circle.coe_exp, mul_div_assoc, mul_comm,
      div_mul_cancel₀ _ hne]
  -- the winding number of the image of the inner equator
  have h2 := (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map f.continuous)
    ⟨fun s : unitInterval => 2 * Real.pi * s, by fun_prop⟩ (fun s => (hf _).symm) 1).2 (by simp)
  have h3 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map f.continuous)) = 1 := by
    have h4 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = 1 :=
      Subsingleton.elim _ _
    have h5 := congrArg (FundamentalGroup.map f (c 0)) h4
    rw [map_one] at h5
    exact h5
  rw [h3, map_one] at h2
  exact one_ne_zero (ofAdd_eq_one.1 h2.symm)

/-! ### The projective line of real projective three-space is not fibred -/

noncomputable section ProjectiveLine

open Manifold3 Quaternion

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

/-- The quaternion `i`. -/
def quaternionI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The quaternion `cos s + (sin s) i`: the points of a great circle of the unit quaternions. -/
def quaternionArc (s : ℝ) : ℍ[ℝ] := Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • quaternionI

/-- The real part of the quaternion `i`. -/
theorem quaternionI_re : quaternionI.re = 0 := rfl

/-- The first imaginary part of the quaternion `i`. -/
theorem quaternionI_imI : quaternionI.imI = 1 := rfl

/-- The second imaginary part of the quaternion `i`. -/
theorem quaternionI_imJ : quaternionI.imJ = 0 := rfl

/-- The third imaginary part of the quaternion `i`. -/
theorem quaternionI_imK : quaternionI.imK = 0 := rfl

/-- The real part of `cos s + (sin s) i`. -/
@[simp] theorem quaternionArc_re (s : ℝ) : (quaternionArc s).re = Real.cos s := by
  simp [quaternionArc, Quaternion.re_smul, quaternionI_re]

/-- The first imaginary part of `cos s + (sin s) i`. -/
@[simp] theorem quaternionArc_imI (s : ℝ) : (quaternionArc s).imI = Real.sin s := by
  simp [quaternionArc, quaternionI_imI]

/-- The second imaginary part of `cos s + (sin s) i`. -/
@[simp] theorem quaternionArc_imJ (s : ℝ) : (quaternionArc s).imJ = 0 := by
  simp [quaternionArc, quaternionI_imJ]

/-- The third imaginary part of `cos s + (sin s) i`. -/
@[simp] theorem quaternionArc_imK (s : ℝ) : (quaternionArc s).imK = 0 := by
  simp [quaternionArc, quaternionI_imK]

/-- The great circle of the unit quaternions is a smooth curve. -/
theorem contDiff_quaternionArc : ContDiff ℝ ∞ quaternionArc :=
  (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

/-- The quaternion `cos s + (sin s) i` has norm one. -/
theorem quaternionArc_mem_sphere (s : ℝ) : quaternionArc s ∈ sphere (0 : ℍ[ℝ]) 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
    sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp

/-- Half a turn along the great circle leads to the opposite quaternion. -/
theorem quaternionArc_add_pi (s : ℝ) : quaternionArc (s + Real.pi) = -quaternionArc s := by
  ext <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- The velocity of the great circle of the unit quaternions. -/
theorem hasDerivAt_quaternionArc (s : ℝ) :
    HasDerivAt quaternionArc (-Real.sin s • (1 : ℍ[ℝ]) + Real.cos s • quaternionI) s :=
  ((Real.hasDerivAt_cos s).smul_const (1 : ℍ[ℝ])).add
    ((Real.hasDerivAt_sin s).smul_const quaternionI)

/-- The velocity of the great circle does not vanish. -/
theorem deriv_quaternionArc_ne_zero (s : ℝ) :
    -Real.sin s • (1 : ℍ[ℝ]) + Real.cos s • quaternionI ≠ 0 := by
  intro h0
  have h5 := congrArg (fun q : ℍ[ℝ] => q.re) h0
  have h6 := congrArg (fun q : ℍ[ℝ] => q.imI) h0
  simp [Quaternion.re_smul, quaternionI_re, quaternionI_imI] at h5 h6
  have := Real.sin_sq_add_cos_sq s
  rw [h5, h6] at this
  norm_num at this

/-- Two points of the great circle are equal or opposite only when their parameters differ by a
multiple of `π`. -/
theorem exists_int_of_quaternionArc_eq {s t : ℝ}
    (h : quaternionArc s = quaternionArc t ∨ quaternionArc s = -quaternionArc t) :
    ∃ k : ℤ, s - t = k * Real.pi := by
  have hsin : Real.sin (s - t) = 0 := by
    rw [Real.sin_sub]
    rcases h with h | h
    · have h1 : Real.cos s = Real.cos t := by
        simpa using congrArg (fun q : ℍ[ℝ] => q.re) h
      have h2 : Real.sin s = Real.sin t := by
        simpa using congrArg (fun q : ℍ[ℝ] => q.imI) h
      rw [h1, h2]; ring
    · have h1 : Real.cos s = -Real.cos t := by
        simpa using congrArg (fun q : ℍ[ℝ] => q.re) h
      have h2 : Real.sin s = -Real.sin t := by
        simpa using congrArg (fun q : ℍ[ℝ] => q.imI) h
      rw [h1, h2]; ring
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hsin
  exact ⟨k, hk.symm⟩

/-- The **projective line** of real projective three-space: the knot which is the image of the
great circle `s ↦ cos s + (sin s) i` of the unit quaternions in the orbit space of the subgroup
`{1, -1}`.  The great circle covers it twice, so it is parametrised by half the angle. -/
def projectiveLine : Link (𝓡 3) (SphereQuotient Quaternion.signSubgroup) 1 where
  toFun _ t := SphereQuotient.mk Quaternion.signSubgroup
    ⟨quaternionArc (t / 2), quaternionArc_mem_sphere _⟩
  contMDiff' _ := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun t : ℝ =>
        (⟨quaternionArc (t / 2), quaternionArc_mem_sphere _⟩ : sphere (0 : ℍ[ℝ]) 1)) :=
      Manifold.contMDiff_sphere_of_contDiff
        (contDiff_quaternionArc.comp (contDiff_id.div_const 2)) fun t => quaternionArc_mem_sphere _
    exact ((SphereQuotient.isLocalDiffeomorph_mk Quaternion.signSubgroup).contMDiff.of_le
      le_top).comp h1
  periodic' _ t := by
    refine (SphereQuotient.mk_signSubgroup_eq_mk_iff.2 (Or.inr ?_)).symm
    apply Subtype.ext
    show quaternionArc ((t + 2 * Real.pi) / 2) = -quaternionArc (t / 2)
    rw [show (t + 2 * Real.pi) / 2 = t / 2 + Real.pi by ring, quaternionArc_add_pi]
  mfderiv_ne_zero' _ t := by
    set a : ℝ → sphere (0 : ℍ[ℝ]) 1 := fun t =>
      ⟨quaternionArc (t / 2), quaternionArc_mem_sphere _⟩ with ha
    have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ a :=
      Manifold.contMDiff_sphere_of_contDiff
        (contDiff_quaternionArc.comp (contDiff_id.div_const 2)) fun t => quaternionArc_mem_sphere _
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) a t := h1.mdifferentiableAt (by simp)
    have hloc := SphereQuotient.isLocalDiffeomorph_mk Quaternion.signSubgroup
    have h3 : MDifferentiableAt (𝓡 3) (𝓡 3) (SphereQuotient.mk Quaternion.signSubgroup) (a t) :=
      hloc.mdifferentiable (by simp) (a t)
    have hd : deriv (fun s => (a s : ℍ[ℝ])) t ≠ 0 := by
      have h4 : HasDerivAt (quaternionArc ∘ fun s : ℝ => s / 2)
          ((1 / 2 : ℝ) • (-Real.sin (t / 2) • (1 : ℍ[ℝ]) + Real.cos (t / 2) • quaternionI)) t :=
        (hasDerivAt_quaternionArc (t / 2)).scomp t ((hasDerivAt_id' t).div_const 2)
      rw [show (fun s => (a s : ℍ[ℝ])) = quaternionArc ∘ fun s : ℝ => s / 2 from rfl, h4.deriv]
      exact smul_ne_zero (by norm_num) (deriv_quaternionArc_ne_zero _)
    have h5 := Manifold.mfderiv_sphere_ne_zero_of_deriv_ne_zero h2 hd
    have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (SphereQuotient.mk Quaternion.signSubgroup ∘ a) t =
        (mfderiv (𝓡 3) (𝓡 3) (SphereQuotient.mk Quaternion.signSubgroup) (a t)).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) a t) := mfderiv_comp t h3 h2
    intro h0
    apply h5
    have h6 : (mfderiv (𝓡 3) (𝓡 3) (SphereQuotient.mk Quaternion.signSubgroup) (a t)).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) a t) = 0 := hcomp.symm.trans h0
    refine ContinuousLinearMap.ext fun v => ?_
    have h7 := DFunLike.congr_fun h6 v
    have hinj := (hloc.mfderivToContinuousLinearEquiv (by simp) (a t)).injective
    exact hinj (h7.trans (map_zero _).symm)
  injective' i j s t h := by
    refine ⟨Subsingleton.elim i j, ?_⟩
    have h1 := SphereQuotient.mk_signSubgroup_eq_mk_iff.1 h
    have h2 : quaternionArc (t / 2) = quaternionArc (s / 2) ∨
        quaternionArc (t / 2) = -quaternionArc (s / 2) := by
      rcases h1 with h1 | h1
      · exact Or.inl (congrArg Subtype.val h1)
      · exact Or.inr (congrArg Subtype.val h1)
    obtain ⟨k, hk⟩ := exists_int_of_quaternionArc_eq h2
    refine ⟨-k, ?_⟩
    push_cast
    linarith

/-- The covering of real projective three-space by the unit sphere of Euclidean four-space. -/
def sphereToProjective (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    SphereQuotient signSubgroup :=
  SphereQuotient.mk signSubgroup (unitSphereHomeomorph.symm y)

/-- The covering of projective space by the sphere is continuous. -/
theorem continuous_sphereToProjective : Continuous sphereToProjective :=
  (SphereQuotient.continuous_mk _).comp unitSphereHomeomorph.symm.continuous

/-- The covering of projective space by the sphere is an open map. -/
theorem isOpenMap_sphereToProjective : IsOpenMap sphereToProjective :=
  (SphereQuotient.isOpenMap_mk _).comp unitSphereHomeomorph.symm.isOpenMap

/-- The covering of projective space by the sphere is surjective. -/
theorem surjective_sphereToProjective : Function.Surjective sphereToProjective :=
  (SphereQuotient.mk_surjective _).comp unitSphereHomeomorph.symm.surjective

/-- Two points of the sphere have the same image in projective space exactly when they are equal
or opposite. -/
theorem sphereToProjective_eq_iff {y y' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    sphereToProjective y = sphereToProjective y' ↔ y' = y ∨ y' = -y := by
  unfold sphereToProjective
  rw [SphereQuotient.mk_signSubgroup_eq_mk_iff, ← unitSphereHomeomorph_symm_neg,
    unitSphereHomeomorph.symm.injective.eq_iff, unitSphereHomeomorph.symm.injective.eq_iff]

/-- The parametrisation of the projective line. -/
theorem projectiveLine_apply (i : Fin 1) (t : ℝ) :
    projectiveLine i t = SphereQuotient.mk signSubgroup
      ⟨quaternionArc (t / 2), quaternionArc_mem_sphere _⟩ :=
  rfl

/-- A point of projective space lies on the projective line exactly when it is the image of a
point `cos s + (sin s) i` of the great circle of the unit quaternions. -/
theorem mem_carrier_projectiveLine {P : SphereQuotient signSubgroup} :
    P ∈ projectiveLine.carrier ↔ ∃ s : ℝ,
      SphereQuotient.mk signSubgroup ⟨quaternionArc s, quaternionArc_mem_sphere s⟩ = P := by
  simp only [Link.carrier, mem_iUnion, mem_range]
  constructor
  · rintro ⟨_, t, rfl⟩
    exact ⟨t / 2, rfl⟩
  · rintro ⟨s, rfl⟩
    refine ⟨0, 2 * s, ?_⟩
    rw [projectiveLine_apply]
    exact congrArg (SphereQuotient.mk signSubgroup) (Subtype.ext (by
      show quaternionArc (2 * s / 2) = quaternionArc s
      rw [mul_div_cancel_left₀ s two_ne_zero]))

/-- The preimage of the projective line in the sphere of Euclidean four-space is the great
circle `x₂ = x₃ = 0`. -/
theorem sphereToProjective_mem_carrier_iff {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    sphereToProjective y ∈ projectiveLine.carrier ↔ y ∈ Sphere3.greatCircle := by
  rw [mem_carrier_projectiveLine]
  have hc := unitSphereHomeomorph_symm_coord y
  have h0 : y.1 0 = (unitSphereHomeomorph.symm y : ℍ[ℝ]).re := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) hc
  have h1 : y.1 1 = (unitSphereHomeomorph.symm y : ℍ[ℝ]).imI := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) hc
  have h2 : y.1 2 = (unitSphereHomeomorph.symm y : ℍ[ℝ]).imJ := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) hc
  have h3 : y.1 3 = (unitSphereHomeomorph.symm y : ℍ[ℝ]).imK := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) hc
  constructor
  · rintro ⟨s, hs⟩
    show y.1 2 = 0 ∧ y.1 3 = 0
    rw [h2, h3]
    rcases SphereQuotient.mk_signSubgroup_eq_mk_iff.1 hs with h | h
    · rw [show unitSphereHomeomorph.symm y = _ from h]
      exact ⟨quaternionArc_imJ s, quaternionArc_imK s⟩
    · rw [show unitSphereHomeomorph.symm y = _ from h, coe_neg_sphere]
      simp
  · rintro ⟨hy2, hy3⟩
    rw [h2] at hy2
    rw [h3] at hy3
    set x : ℍ[ℝ] := (unitSphereHomeomorph.symm y : ℍ[ℝ]) with hx
    have hn : x.re ^ 2 + x.imI ^ 2 = 1 := by
      have h4 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 (unitSphereHomeomorph.symm y).2
      have h5 : Quaternion.normSq x = 1 := by
        rw [Quaternion.normSq_eq_norm_mul_self, h4, mul_one]
      rw [Quaternion.normSq_def', hy2, hy3] at h5
      linarith
    set z : ℂ := ⟨x.re, x.imI⟩ with hz
    have hzn : ‖z‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
        Complex.normSq_mk, ← sq, ← sq]
      exact hn
    have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hzn; exact zero_ne_one hzn
    refine ⟨Complex.arg z, ?_⟩
    refine congrArg (SphereQuotient.mk signSubgroup) (Subtype.ext ?_)
    show quaternionArc (Complex.arg z) = x
    ext
    · rw [quaternionArc_re, Complex.cos_arg hz0, hzn, div_one]
    · rw [quaternionArc_imI, Complex.sin_arg, hzn, div_one]
    · rw [quaternionArc_imJ, hy2]
    · rw [quaternionArc_imK, hy3]

/-- The projective line is the image in projective space of the great circle of the unit
quaternions `a + b i`, those whose last two components vanish. -/
theorem carrier_projectiveLine :
    projectiveLine.carrier = SphereQuotient.mk signSubgroup ''
      {x : sphere (0 : ℍ[ℝ]) 1 | (x : ℍ[ℝ]).imJ = 0 ∧ (x : ℍ[ℝ]).imK = 0} := by
  ext P
  obtain ⟨x, rfl⟩ := SphereQuotient.mk_surjective signSubgroup P
  have h1 : SphereQuotient.mk signSubgroup x = sphereToProjective (unitSphereHomeomorph x) := by
    unfold sphereToProjective
    rw [Homeomorph.symm_apply_apply]
  have h2 : ((unitSphereHomeomorph x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) 2 = (x : ℍ[ℝ]).imJ := by
    rw [coe_unitSphereHomeomorph]; rfl
  have h3 : ((unitSphereHomeomorph x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) 3 = (x : ℍ[ℝ]).imK := by
    rw [coe_unitSphereHomeomorph]; rfl
  have h4 : SphereQuotient.mk signSubgroup x ∈ projectiveLine.carrier ↔
      (x : ℍ[ℝ]).imJ = 0 ∧ (x : ℍ[ℝ]).imK = 0 := by
    rw [h1, sphereToProjective_mem_carrier_iff, ← h2, ← h3]
    exact Iff.rfl
  rw [h4]
  constructor
  · exact fun h => ⟨x, h, rfl⟩
  · rintro ⟨x', hx', h⟩
    rcases SphereQuotient.mk_signSubgroup_eq_mk_iff.1 h with rfl | rfl
    · exact hx'
    · have h5 : ((-x' : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = -(x' : ℍ[ℝ]) := coe_neg_sphere x'
      rw [h5]
      simpa using hx'

/-- The covering of the complement of the projective line by the complement of the great circle
of the sphere. -/
def projectiveLineCover (y : ↥(Sphere3.greatCircleᶜ)) : ↥(projectiveLine.carrierᶜ) :=
  ⟨sphereToProjective y.1, fun h => y.2 (sphereToProjective_mem_carrier_iff.1 h)⟩

/-- The covering of the complement of the projective line is continuous. -/
theorem continuous_projectiveLineCover : Continuous projectiveLineCover :=
  (continuous_sphereToProjective.comp continuous_subtype_val).subtype_mk _

/-- The covering of the complement of the projective line is surjective. -/
theorem surjective_projectiveLineCover : Function.Surjective projectiveLineCover := by
  rintro ⟨P, hP⟩
  obtain ⟨y, rfl⟩ := surjective_sphereToProjective P
  exact ⟨⟨y, fun h => hP (sphereToProjective_mem_carrier_iff.2 h)⟩, rfl⟩

/-- The covering of the complement of the projective line is an open map. -/
theorem isOpenMap_projectiveLineCover : IsOpenMap projectiveLineCover := by
  intro U hU
  have h1 : IsOpen (Subtype.val '' U) :=
    Sphere3.isClosed_greatCircle.isOpen_compl.isOpenMap_subtype_val U hU
  have h3 : projectiveLineCover '' U =
      Subtype.val ⁻¹' (sphereToProjective '' (Subtype.val '' U)) := by
    ext P
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.1, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
      exact ⟨y, hy, Subtype.ext h⟩
  rw [h3]
  exact (isOpenMap_sphereToProjective _ h1).preimage continuous_subtype_val

/-- Two points off the great circle have the same image in the complement of the projective line
exactly when they are equal or opposite. -/
theorem projectiveLineCover_eq_iff {y y' : ↥(Sphere3.greatCircleᶜ)} :
    projectiveLineCover y = projectiveLineCover y' ↔ y'.1 = y.1 ∨ y'.1 = -y.1 := by
  rw [Subtype.ext_iff]
  exact sphereToProjective_eq_iff

/-- **The complement of the projective line is a circle up to homotopy**: it is the quotient of
the complement of a great circle of the sphere by the antipodal map, and the deformation of that
complement onto a circle commutes with the antipodal map. -/
theorem nonempty_homotopyEquiv_compl_projectiveLine :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(projectiveLine.carrierᶜ) Circle) := by
  refine ContinuousMap.HomotopyEquiv.nonempty_of_quotient continuous_projectiveLineCover
    isOpenMap_projectiveLineCover surjective_projectiveLineCover Circle.isQuotientMap_sq
    Sphere3.toCircle Sphere3.ofCircle Sphere3.deformation Sphere3.deformation_zero
    Sphere3.deformation_one Sphere3.toCircle_ofCircle ?_ ?_ ?_
  · intro y y' h
    rcases projectiveLineCover_eq_iff.1 h with h1 | h1
    · rw [Subtype.ext h1]
    · exact (Sphere3.toCircle_sq_eq_of_neg h1).symm
  · intro v v' h
    rcases Circle.eq_or_eq_neg_of_sq_eq h with rfl | rfl
    · rfl
    · exact projectiveLineCover_eq_iff.2 (Or.inr (Sphere3.ofCircle_neg v))
  · intro s y y' h
    rcases projectiveLineCover_eq_iff.1 h with h1 | h1
    · rw [Subtype.ext h1]
    · exact projectiveLineCover_eq_iff.2 (Or.inr (Sphere3.deformation_neg s h1))

/-- The complement of the projective line is path-connected. -/
theorem pathConnectedSpace_compl_projectiveLine :
    PathConnectedSpace ↥(projectiveLine.carrierᶜ) :=
  surjective_projectiveLineCover.pathConnectedSpace continuous_projectiveLineCover

/-- The group of the projective line is cyclic: the fundamental group of its complement is
infinite cyclic at every base point. -/
theorem isCyclic_fundamentalGroup_compl_projectiveLine (x : ↥(projectiveLine.carrierᶜ)) :
    IsCyclic (FundamentalGroup ↥(projectiveLine.carrierᶜ) x) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_compl_projectiveLine
  let φ := (FundamentalGroup.mulEquivOfHomotopyEquiv e x).trans
    (Circle.fundamentalGroupEquiv (e x))
  exact isCyclic_of_surjective φ.symm φ.symm.surjective

/-- **The projective line bounds no disc**: it has no Seifert surface of genus zero.  A loop in
a disc is null-homotopic, while the projective line, run once, lifts to half a great circle of
the sphere, which is not closed. -/
theorem not_isSeifertSurface_projectiveLine_disc :
    ¬ ∃ F, IsSeifertSurface projectiveLine F ∧ Surface.IsOfType F 0 1 0 := by
  rintro ⟨F, hF, h0⟩
  have hper : projectiveLine 0 (2 * Real.pi) = projectiveLine 0 0 := by
    have := projectiveLine.periodic 0 0
    rwa [zero_add] at this
  let κ : Path (projectiveLine 0 0) (projectiveLine 0 0) :=
    { toFun := fun t => projectiveLine 0 (2 * Real.pi * t)
      continuous_toFun := (projectiveLine.contMDiff 0).continuous.comp (by fun_prop)
      source' := by simp
      target' := by simpa using hper }
  have hκ : κ.Homotopic (Path.refl _) := h0.homotopic_refl κ fun t =>
    hF.carrier_subset (mem_iUnion.2 ⟨0, mem_range_self _⟩)
  let Γ : C(I, sphere (0 : ℍ[ℝ]) 1) :=
    ⟨fun t => ⟨quaternionArc (Real.pi * t), quaternionArc_mem_sphere _⟩,
      (contDiff_quaternionArc.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hΓ : ∀ t, SphereQuotient.mk signSubgroup (Γ t) = κ t := fun t =>
    congrArg (SphereQuotient.mk signSubgroup) (Subtype.ext (by
      show quaternionArc (Real.pi * t) = quaternionArc (2 * Real.pi * t / 2)
      rw [show 2 * Real.pi * (t : ℝ) / 2 = Real.pi * t by ring]))
  have h1 := (SphereQuotient.isCoveringMap_mk
    signSubgroup).apply_one_eq_apply_zero_of_homotopic_refl hκ Γ hΓ
  have h2 : quaternionArc (Real.pi * ((1 : I) : ℝ)) = quaternionArc (Real.pi * ((0 : I) : ℝ)) :=
    congrArg Subtype.val h1
  have h3 := congrArg (fun q : ℍ[ℝ] => q.re) h2
  simp at h3
  norm_num at h3

/-- **The projective line is not fibred**: the knot of real projective three-space which is the
image of a great circle of the sphere is not a fibred knot.  Its group is cyclic, so a fibre
surface would be a disc, and the projective line bounds no disc. -/
theorem not_isFibred_projectiveLine : ¬ IsFibred projectiveLine := by
  intro h
  obtain ⟨F, hF⟩ := isFibred_iff_exists_isFibreSurface.1 h
  have := pathConnectedSpace_compl_projectiveLine
  exact not_isSeifertSurface_projectiveLine_disc ⟨F, hF.isSeifertSurface,
    hF.isOfType_zero_of_isCyclic isCyclic_fundamentalGroup_compl_projectiveLine⟩

end ProjectiveLine

end Knot
