/-
Solutions of the equation without a perturbation on a line over a three-orbifold.
-/
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlatCritical
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlatIndices
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlatLine
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.FixedProblem
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.LiftedStabilizers
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SameLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.EndSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SymmetricSolutions

/-!
# Solutions on a line

On a line over a three-orbifold without a perturbation let the index of each connection without
charge be zero.  Then the regular solutions are the flat connections.  If all flat connections on
the slice correspond under automorphisms, then this is also so on the line.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.twice`: the same slice at both ends of a line.

## Main results

* `FurtherProofs.Orbifold.Family.isRegularBelow_univ`: regular data on the whole orbifold.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isRegularBelow_zero`: on a line the solutions are
  regular up to the dimension zero.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.areSymmetric_of_isRegular`: **the regular
  solutions on a line** correspond under automorphisms.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.liftsStabilizers_zero`: automorphisms extend from
  the slice.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isRegular_of_isCritical`: flat connections
  extend from the slice.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Everywhere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {W : F.Ends N ε} {P : Family F Λ} {K : Set Λ} {k : ℤ}

/-- **Regular data on the whole orbifold**: there are no other bundles. -/
theorem Family.isRegularBelow_univ
    (h : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ K} k) :
    P.IsRegularBelow W univ K k := by
  have h0 (Q : Perturbation F) : Q.IsWithin univ :=
    ⟨subset_univ _, fun h _ _ => congrFun (congrArg _ ((eqOn_univ _ _).1 h)) _⟩
  have hP : P.IsWithin univ := ⟨h0 _, fun _ => h0 _⟩
  refine isRegularBelow_of_forall_exists isClosed_univ (fun x _ => mem_univ x) hP (ι := Unit)
    (fun _ => .refl F univ) (fun T'' F'' h'' =>
      ⟨(), fun _ => .refl ℝ ℍ[ℝ], ∅, empty_disjoint _, ?_⟩) fun _ x => ?_
  · obtain ⟨L, hL, -, hLC, hj⟩ := h''.exists_isIdentification
    obtain rfl := disjoint_univ.1 hLC
    have hj' : F''.toMetricBundle.IsIdentification F.toMetricBundle (.refl M) :=
      hj.of_eqOnSource ⟨by simp, fun _ _ => rfl⟩
    exact
      { source_eq := rfl
        target_eq := rfl
        isPositive := hj'.toIsIdentification.isPositive
        isCovered := hj'.isCovered
        map_mul := fun _ _ _ => rfl
        isCompact := isCompact_empty
        isIdentification := by simpa using hj'
        lift_eq := fun _ => rfl }
  · have hr := QuaternionBundle.IsRelative.refl F univ
    have h1 : (P.problem fun _ _ => ()).Coincides
        ((hr.carryFamily isClosed_univ hP).problem fun _ _ => ()) := by
      refine ⟨rfl, rfl, fun l hA hw => ?_⟩
      have h1 := hA.1.add (QuaternionBundle.isConnection_toForm hw)
      exact hr.term_carryFamily isClosed_univ hP h1 h1 (fun _ _ => rfl) l
    exact h1.isRegularTo_iff.2 (h x)

omit [I.Boundaryless] [T2Space M] in
/-- **The equation without a perturbation** commutes with all automorphisms. -/
theorem QuaternionBundle.mem_commutingData_zero (𝒰 : Subgroup (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) :
    (((0 : Perturbation F).family Unit).metric (), ((0 : Perturbation F).family Unit).term ()) ∈
      F.commutingData 𝒰 := fun U _ b h A _ x => by
  rw [Perturbation.family_term]
  exact (map_zero _).symm

end Everywhere

/-- Automorphisms which differ by a gauge transformation carry a class to the same class. -/
theorem SliceDatum.Carries.eq_of_div_mem {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {N : SliceDatum J}
    {u v : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c d : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {hu : N.bundle.IsTurn N.bundle u c} {hv : N.bundle.IsTurn N.bundle v d}
    {x y z : N.CriticalClass} (h : Carries hu x y) (h' : Carries hv x z)
    (huv : u / v ∈ N.bundle.innerAutomorphisms) : y = z := by
  obtain ⟨A, rfl⟩ := x.exists_rep
  obtain ⟨B, rfl, hB⟩ := h.exists_eq rfl
  obtain ⟨C, rfl, hC⟩ := h'.exists_eq rfl
  have h1 := hu.isGaugeEquivalent_of_mul_inv_mem hv (div_eq_mul_inv u v ▸ huv) A.2.1
  rw [hB, hC] at h1
  exact Quotient.sound h1

/-- The same slice at both ends of a line. -/
abbrev SliceDatum.twice {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} (K : SliceDatum J) : Fin 1 ⊕ Fin 1 → SliceDatum J :=
  Sum.elim (fun _ => K) fun _ => K

namespace QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {K : SliceDatum J}

variable {T : MetricFrame (𝓘(ℝ, ℝ).prod J) (ℝ × K.Slice) 4} {F : QuaternionBundle T}
  (W : F.Ends (Sum.elim (fun _ : Fin 1 => K) fun _ : Fin 1 => K)
    (Sum.elim (fun _ => -1) fun _ => 1))
  {U : ℝ × K.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {r : ℝ}
  {G : ∀ k, Subgroup ((Sum.elim (fun _ : Fin 1 => K) (fun _ : Fin 1 => K) k).Slice →
    ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

/-- **Static automorphisms of a line** with a given slice, up to gauge transformations. -/
theorem exists_static_of_mem
    (hU : K.bundle.cylinder.toMetricBundle.IsCovered F.toMetricBundle (.refl _) U)
    (hUm : ∀ x p q, U x (p * q) = U x p * U x q)
    (hUr : ∀ t y, t < -r → (W.endAt (.inl 0)).map (t, y) = (t, y) ∧ U (t, y) = .refl ℝ ℍ[ℝ])
    (hG : ∀ k, (K.twice k).bundle.automorphisms ≤ G k)
    {u : (K.twice (.inl 0)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hu : u ∈ (K.twice (.inl 0)).bundle.automorphisms) :
    ∃ V ∈ W.staticSymmetries G,
      W.sliceHom (.inl 0) V / u ∈ (K.twice (.inl 0)).bundle.innerAutomorphisms := by
  obtain ⟨V₀, hV₀, h1⟩ := exists_mem_automorphisms W hU hUm hUr hu
  obtain ⟨V, hV, h2⟩ := exists_div_mem (Z := G) (W := W)
    (fun k => (K.twice k).bundle.innerAutomorphisms_le.trans (hG k)) (U := V₀)
      ⟨hV₀, 0, fun k t ht => hG k (W.slice_mem_automorphisms hV₀ ht)⟩
  refine ⟨V, hV, ?_⟩
  have h3 : (1 : ℝ) < -1 * -(max r 0 + 2) := by linarith [le_max_right r 0]
  have h4 := hasSlice_one (W := W) h2 (.inl 0) (-(max r 0 + 2))
    ((by norm_num : (1 / 4 : ℝ) < 1).trans h3)
  rw [div_one] at h4
  have h5 : W.sliceHom (.inl 0) V / u = fun y =>
      (V / V₀) ((W.endAt (.inl 0)).map (-(max r 0 + 2), y)) := funext fun y =>
    congrArg₂ (· / ·) (apply_eq_sliceHom hV (k := .inl 0) (p := (-(max r 0 + 2), y)) h3).symm
      (h1 (-(max r 0 + 2)) y (by linarith [le_max_left r 0])).symm
  exact h5 ▸ h4

omit [J.Boundaryless] in
private theorem connectedSpace_line [ConnectedSpace K.Slice] (k) :
    ConnectedSpace (K.twice k).Slice := by
  rcases k with k | k <;> exact ‹ConnectedSpace K.Slice›

private theorem isRegular_line (hK : K.term.IsRegular) (k) : (K.twice k).term.IsRegular := by
  rcases k with k | k <;> exact hK

variable (hK0 : ∀ A y, K.term.toFun A y = 0)
include hK0

omit [J.Boundaryless] in
private theorem term_eq_zero (k A y) : (K.twice k).term.toFun A y = 0 := by
  rcases k with k | k
  exacts [hK0 A y, hK0 A y]

omit [J.Boundaryless] in
/-- **The equation without a perturbation** is that of the slices. -/
theorem isCylindrical_zero : ((0 : Perturbation F).family Unit).IsCylindrical W :=
  W.isCylindrical_of_term_eq_zero (term_eq_zero hK0)

variable [ConnectedSpace K.Slice] (hK : K.term.IsRegular) (hd : W.HasIndices 0 0)
include hK hd

/-- **Regular solutions on a line** are flat. -/
theorem curvature_eq_zero_of_isRegular {A : ℝ × K.Slice → FormSpace}
    {x : ∀ k, (K.twice k).CriticalClass}
    (hA : ((), A) ∈ (((0 : Perturbation F).family Unit).problem fun _ _ => ()).solutions
      {z | z.2 ∈ W.withLimits x})
    (hr : (((0 : Perturbation F).family Unit).problem fun _ _ => ()).IsRegular ((), A)) (i j p) :
    F.curvature A i j p = 0 := by
  have (k : Fin 1 ⊕ Fin 1) : ConnectedSpace (K.twice k).Slice := connectedSpace_line k
  exact (HasIndices.eq_zero_of_nonpos (P := (0 : Perturbation F).family Unit) hd
    (isRegular_line hK) (isCylindrical_zero W hK0) rfl
      (fun A x => congrFun (congrFun (Perturbation.family_term 0 ()) A) x) le_rfl hA.1 hA.2
        hr.hasDimension le_rfl).2 i j p

section Symmetric

variable (hT : K.frame.cylinder.IsPositive T (.refl _))
  (hU : K.bundle.cylinder.toMetricBundle.IsCovered F.toMetricBundle (.refl _) U)
  (hUm : ∀ x p q, U x (p * q) = U x p * U x q)
  (hUr : ∀ t y, t < -r → (W.endAt (.inl 0)).map (t, y) = (t, y) ∧ U (t, y) = .refl ℝ ℍ[ℝ])
include hT hU hUm hUr

omit hK0 hK hd hT [ConnectedSpace K.Slice] in
/-- **Moved limits** of connections on a line. -/
private theorem exists_carry_mem (hG : ∀ k, (K.twice k).IsUniformGroup (G k))
    (hG' : ∀ k, (K.twice k).bundle.automorphisms ≤ G k)
    {u : (K.twice (.inl 0)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c : (K.twice (.inl 0)).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hu : (K.twice (.inl 0)).bundle.IsTurn (K.twice (.inl 0)).bundle u c)
    {y : (K.twice (.inl 0)).CriticalClass}
    {A : ℝ × K.Slice → FormSpace} {x : ∀ k, (K.twice k).CriticalClass} (hA : A ∈ W.withLimits x)
    (hxy : SliceDatum.Carries hu (x (.inl 0)) y) : ∃ V ∈ W.staticSymmetries G,
      W.sliceHom (.inl 0) V / u ∈ (K.twice (.inl 0)).bundle.innerAutomorphisms ∧
        ∃ b, ∃ h : F.IsTurn F V b, ∃ z : ∀ k, (K.twice k).CriticalClass,
          h.carry A ∈ W.withLimits z ∧ z (.inl 0) = y := by
  obtain ⟨V, hV, h1⟩ := exists_static_of_mem W hU hUm hUr hG' (u := u) ⟨_, hu.isBundleMap⟩
  obtain ⟨q, hq, h2⟩ := exists_carries hG hV
  obtain ⟨b, h⟩ := exists_isTurn hV
  obtain ⟨c', h', hq'⟩ := hq (.inl 0)
  exact ⟨V, hV, h1, b, h, _, h2 b h x A hA, (hq' _).eq_of_div_mem hxy h1⟩

/-- **All regular solutions on a line** correspond under automorphisms, if the flat connections on
the slice do. -/
theorem areSymmetric_of_isRegular (hG : ∀ k, (K.twice k).IsUniformGroup (G k))
    (hG' : ∀ k, (K.twice k).bundle.automorphisms ≤ G k)
    (hKG : K.IsUniformGroup K.bundle.automorphisms)
    (hKO : Subsingleton (K.Orbit K.bundle.automorphisms)) {A A' : ℝ × K.Slice → FormSpace}
    {x x' : ∀ k, (K.twice k).CriticalClass}
    (hA : ((), A) ∈ (((0 : Perturbation F).family Unit).problem fun _ _ => ()).solutions
      {z | z.2 ∈ W.withLimits x})
    (hr : (((0 : Perturbation F).family Unit).problem fun _ _ => ()).IsRegular ((), A))
    (hA' : ((), A') ∈ (((0 : Perturbation F).family Unit).problem fun _ _ => ()).solutions
      {z | z.2 ∈ W.withLimits x'})
    (hr' : (((0 : Perturbation F).family Unit).problem fun _ _ => ()).IsRegular ((), A')) :
    F.AreSymmetric (W.symmetries G) A A' := by
  obtain ⟨p, ⟨u, -, c, hu, hp⟩, hx⟩ := hKG.orbit_eq_iff.1 (hKO.elim
    (SliceDatum.orbit _ (x (.inl 0) : K.CriticalClass))
      (SliceDatum.orbit _ (x' (.inl 0) : K.CriticalClass)))
  obtain ⟨V, hV, -, b, h, z, hz, hzx⟩ :=
    exists_carry_mem W hU hUm hUr hG hG' (u := u) hu hA.2 (hp _)
  have h1 : F.AreSymmetric (W.symmetries G) A (h.carry A) := ⟨V, hV.1, b, h, rfl⟩
  obtain ⟨h2, h3⟩ := h1.isSolution (c := fun _ => ()) (fun _ => mem_commutingData_zero _) hA.1
  have h4 := isGaugeEquivalent_of_flat W hT hU hUm hUr h2.isField.1
    (curvature_eq_zero_of_isRegular W hK0 hK hd ⟨h2, hz⟩ (h3.2 hr)) hA'.1.isField.1
      (curvature_eq_zero_of_isRegular W hK0 hK hd hA' hr') hz hA'.2 (hzx.trans hx)
  exact h1.trans (areSymmetric_of_isGaugeEquivalent (innerAutomorphisms_le
    fun k => (hG k).innerAutomorphisms_le) h2.isField hA'.1.isField h4)

/-- **Automorphisms of the slice** which keep the flat connections extend to the line. -/
theorem liftsStabilizers_zero (hG : ∀ k, (K.twice k).IsUniformGroup (G k))
    (hG' : ∀ k, (K.twice k).bundle.automorphisms ≤ G k)
    {Z : Subgroup ((K.twice (.inl 0)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    (hZ : (K.twice (.inl 0)).IsStabilizer (G (.inl 0)) Z) :
    ((0 : Perturbation F).family Unit).LiftsStabilizers W G (.inl 0) Z := by
  intro x A hA hr u hu
  obtain ⟨c, hu'⟩ := (K.twice (.inl 0)).bundle.exists_isTurn ((hG _).le_automorphisms (hZ.le hu))
  obtain ⟨V, hV, h1, b, h, z, hz, hzx⟩ := exists_carry_mem W hU hUm hUr hG hG' hu' hA.2
    (SliceDatum.carries_self_of_isGaugeEquivalent
      (fun B hB => hZ.isGaugeEquivalent_carry hu' hu hB) _)
  have h2 : F.AreSymmetric (W.symmetries G) A (h.carry A) := ⟨V, hV.1, b, h, rfl⟩
  obtain ⟨h3, h4⟩ := h2.isSolution (c := fun _ => ()) (fun _ => mem_commutingData_zero _) hA.1
  exact ⟨V, hV, h1, b, h, isGaugeEquivalent_of_flat W hT hU hUm hUr h3.isField.1
    (curvature_eq_zero_of_isRegular W hK0 hK hd ⟨h3, hz⟩ (h4.2 hr)) hA.1.isField.1
      (curvature_eq_zero_of_isRegular W hK0 hK hd hA hr) hz hA.2 hzx⟩

end Symmetric

variable [SimplyConnectedSpace (Cover J K.Slice)] {s : Finset (Move J K.Slice)}
  (hs : IsUniformized (univ : Set (Cover J K.Slice)) s)
include hs

/-- **Solutions on a line** are regular up to the dimension zero. -/
theorem isRegularBelow_zero : ((0 : Perturbation F).family Unit).IsRegularBelow W univ univ 0 := by
  have (k : Fin 1 ⊕ Fin 1) : ConnectedSpace (K.twice k).Slice := connectedSpace_line k
  have : SimplyConnectedSpace (Cover (𝓘(ℝ, ℝ).prod J) (ℝ × K.Slice)) :=
    SimplyConnectedSpace.prod (X := ℝ) (Y := Cover J K.Slice)
  have h1 := hs.prod isOpen_univ
  rw [univ_prod_univ] at h1
  exact Family.isRegularBelow_univ fun x => (isRegularTo_zero_of_nonneg h1 W (isRegular_line hK)
    (term_eq_zero hK0) (isCylindrical_zero W hK0) rfl (fun A x => congrFun (congrFun
      (Perturbation.family_term 0 ()) A) x) hd le_rfl).mono fun _ hz => hz.1

variable (hT : K.frame.cylinder.IsPositive T (.refl _))
  (hU : K.bundle.cylinder.toMetricBundle.IsCovered F.toMetricBundle (.refl _) U)
  (hUm : ∀ x p q, U x (p * q) = U x p * U x q)
  (hUr : ∀ t y, t < -r → (W.endAt (.inl 0)).map (t, y) = (t, y) ∧ U (t, y) = .refl ℝ ℍ[ℝ])
include hT hU hUm hUr

/-- **Regular solutions on a line** with a given slice at the left end. -/
theorem exists_isRegular_of_isCritical {B : K.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : K.term.IsCritical B) :
    ∃ (A : ℝ × K.Slice → FormSpace) (B' : {B // K.term.IsCritical B}),
      ((), A) ∈ (((0 : Perturbation F).family Unit).problem fun _ _ => ()).solutions
        {z | z.2 ∈ W.withLimits (Sum.rec (fun _ => (⟦⟨B, hB⟩⟧ : K.CriticalClass))
          fun _ => (⟦B'⟧ : K.CriticalClass))} ∧
      (((0 : Perturbation F).family Unit).problem fun _ _ => ()).IsRegular ((), A) ∧
        W.IsAsymptotic A (Sum.rec (fun _ => B) fun _ => B'.1) := by
  have (k : Fin 1 ⊕ Fin 1) : ConnectedSpace (K.twice k).Slice := connectedSpace_line k
  have h0 : (0 : SliceTerm K.bundle).IsCritical B := ⟨hB.1, fun i y => (hK0 B y ▸ hB.2 i y :)⟩
  obtain ⟨A, hA, hA0, b', hb', hb0', R, hR⟩ :=
    exists_flat_of_slice W hT hU hUm hUr hB.1 h0.curvature_eq_zero
  let B' : {B // K.term.IsCritical B} := ⟨b', hb', fun i y => by rw [hb0', zero_add, hK0]; rfl⟩
  have h1 : (∀ k : Fin 1, ∀ t y, R < -1 * t → A ((W.endAt (.inl k)).map (t, y)) = liftForm (B y)) ∧
      ∀ k : Fin 1, ∀ t y, R < 1 * t → A ((W.endAt (.inr k)).map (t, y)) = liftForm (b' y) :=
    ⟨fun k t y ht => Subsingleton.elim 0 k ▸ (hR t y).1 (by linarith),
      fun k t y ht => Subsingleton.elim 0 k ▸ (hR t y).2 (by linarith)⟩
  have h2 (k : Fin 1 ⊕ Fin 1) : (W.toEnd k).IsConstantAfter A (Sum.rec (fun _ =>
      (⟦⟨B, hB⟩⟧ : K.CriticalClass)) (fun _ => (⟦B'⟧ : K.CriticalClass)) k) R := by
    rcases k with k | k
    exacts [⟨⟨B, hB⟩, rfl, h1.1 k⟩, ⟨B', rfl, h1.2 k⟩]
  have hs' : (((0 : Perturbation F).family Unit).problem fun _ _ => ()).IsSolution ((), A) :=
    (Family.isSolution_problem_iff _ fun _ => rfl).2 ⟨⟨hA, fun i p => by
      rw [Perturbation.family_term]
      simp [selfDualCurvature, PropertyP.selfDual, hA0]⟩, W.exists_norm_le hA h2⟩
  have hx : A ∈ W.withLimits (Sum.rec (fun _ => (⟦⟨B, hB⟩⟧ : K.CriticalClass)) fun _ =>
    (⟦B'⟧ : K.CriticalClass)) := ⟨A, R, hA, .of_isNear (.refl T A), h2⟩
  refine ⟨A, B', ⟨hs', hx⟩, ?_, A, R, ?_, .of_eq (c := 0) fun _ _ => rfl⟩
  · obtain ⟨d, h3, h4⟩ := HasIndices.exists_hasDimension (P := (0 : Perturbation F).family Unit)
      (isRegular_line hK) hd (isCylindrical_zero W hK0).isAdapted
        (F.theory.isCondition_of_subsingleton fun (_ : Unit) _ => ()) (fun _ => .one) hs'.isField
          hs'.equation_eq_zero hx
    have h5 : F.charge A = 0 := by simp [charge, chargeDensity, hA0]
    obtain rfl : d = 0 := by
      rw [h5, mul_zero, zero_add, add_sub_cancel_right] at h4
      exact Int.cast_eq_zero.1 h4
    exact ((isRegularBelow_zero W hK0 hK hd hs).isRegularTo_self _).isRegular ⟨hs', hx, trivial⟩ h3
      le_rfl
  · rintro (k | k)
    exacts [h1.1 k, h1.2 k]

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
