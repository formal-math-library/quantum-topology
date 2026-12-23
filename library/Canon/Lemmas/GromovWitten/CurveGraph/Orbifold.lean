/-
Integration over spaces glued from products of moduli spaces of stable curves.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Integral
import Canon.Lemmas.GromovWitten.FixedMaps.GluedOrbifold
import Canon.Lemmas.GromovWitten.FixedMaps.ModuliAtlas
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Connected

/-!
# Orbifolds glued from families of stable curves

The curves at the vertices of a graph form a product of moduli spaces of stable curves.  This is an
orbifold, in which a family of curves has as weight the number of its automorphisms, times that of
the automorphisms that all families have.  Relabellings, which permute the curves and give their
marked points new numbers, are isomorphisms of these orbifolds.  So a space that is glued from them
by finite groups of relabellings is again an orbifold, and the integral over it is a sum over the
graphs.

## Main definitions

* `GromovWitten.CurveGraph.IsRelabelling`: the relabellings of families of curves.
* `GromovWitten.CurveGraph.moduliChart`, `GromovWitten.CurveGraph.familyChart`: the charts of the
  moduli spaces of stable curves and of their products.

## Main results

* `GromovWitten.CurveGraph.existsUnique_isGluedIntegral`: integration over the glued spaces.
* `GromovWitten.CurveGraph.isGluedIntegral_apply_eq`: the integral as a sum over the graphs.
-/

open AlgebraicTopology FurtherTheory Filter Function GromovWitten.FixedMaps MulAction
open StableMappingClass.Moduli StableMappingClass.Recon Topology

universe u

noncomputable section

/-- **Maps of products lift to charts** if their components do. -/
theorem StableMappingClass.Moduli.OrbifoldChart.exists_isLift_pi {N N' : ℕ} {e : Fin N → ℕ}
    {e' : Fin N' → ℕ} {Z : Fin N → Type u} {Z' : Fin N' → Type u} [∀ i, TopologicalSpace (Z i)]
    [∀ i, TopologicalSpace (Z' i)] {c : ∀ i, OrbifoldChart (e i) (Z i)}
    {c' : ∀ i, OrbifoldChart (e' i) (Z' i)} {F : (∀ i, Z i) → ∀ i, Z' i}
    (h : ∀ j, ∃ i f φ, (c i).IsLift (c' j) f φ ∧ ∀ x, F x j = f (x i)) :
    ∃ φ, (OrbifoldChart.pi c).IsLift (OrbifoldChart.pi c') F φ := by
  choose τ f φ hφ hF using h
  have hτ (j) : Tendsto (fun v => piCoord e v (τ j)) (𝓝 0) (𝓝 0) :=
    ((continuous_apply (τ j)).comp (piCoord e).continuous).tendsto' _ _ (by simp)
  refine ⟨fun v => (piCoord e').symm fun j => φ j (piCoord e v (τ j)), ?_, ?_, ?_⟩
  · simp only [map_zero, Pi.zero_apply, (hφ _).map_zero]
    exact map_zero (piCoord e').symm
  · filter_upwards [eventually_all.2 fun j => (hτ j).eventually (hφ j).differentiableAt] with v hv
    exact (piCoord e').symm.differentiableAt.comp v (differentiableAt_pi.2 fun j =>
      (hv j).comp v (differentiableAt_pi.1 (piCoord e).differentiableAt (τ j)))
  · filter_upwards [eventually_all.2 fun j => (hτ j).eventually (hφ j).apply_eq] with v hv
    funext j
    rw [hF]
    simpa [OrbifoldChart.pi] using hv j

namespace GromovWitten.CurveGraph

open StableNodalCurve (Moduli)

attribute [local instance] StableMappingClass.Moduli.t2Space
  StableMappingClass.Moduli.compactSpace_moduli

/-- The charts of the moduli spaces of stable curves, in which a curve has the number of its
automorphisms as weight, and to which relabellings lift. -/
def moduliChart (g n : ℕ) : Moduli g n → OrbifoldChart (3 * g + n - 3) (Moduli g n) :=
  exists_moduliAtlas.choose_spec.choose g n

variable {V V' : Type} {N N' : ℕ} (e : Fin N ≃ V) (e' : Fin N' ≃ V') {g n : V → ℕ} {g' n' : V' → ℕ}

/-- The charts of a product of moduli spaces whose factors are numbered by `e`. -/
def familyChart (g n : V → ℕ) (x : ∀ v, Moduli (g v) (n v)) :
    OrbifoldChart (∑ i, (3 * g (e i) + n (e i) - 3)) (∀ v, Moduli (g v) (n v)) :=
  (OrbifoldChart.pi fun i => moduliChart (g (e i)) (n (e i)) (x (e i))).mapHomeomorph
    (.piCongrLeft (Y := fun v => Moduli (g v) (n v)) e)

/-- **The orbifold of the families of curves.**  A family has as weight the number of its
automorphisms, times a number `m`, and the integral is that over the product of the moduli spaces,
divided by `m`. -/
theorem exists_isOrbifoldAtlas [Fintype V] (hs : ∀ v, 2 < 2 * g v + n v) {m : ℕ} (hm : m ≠ 0) :
    ∃ (K : Type) (_ : Group K) (_ : Finite K) (weight : (∀ v, Moduli (g v) (n v)) → ℕ)
      (h : IsOrbifoldAtlas weight fun x => (familyChart e g n x).enlarge K),
      (∀ C : ∀ v, StableNodalCurve (g v) (n v),
        weight (fun v => .mk (C v)) = m * ∏ v, Nat.card (automorphisms (C v))) ∧
      h.integral = (m : ℂ)⁻¹ • integral e g n := by
  obtain ⟨hw, hI, -⟩ := exists_moduliAtlas.choose_spec.choose_spec.choose_spec
  have := NeZero.mk hm
  have := fun i => connectedSpace_moduli (hs (e i))
  let K := Multiplicative (ZMod m)
  have hK : Nat.card K = m := by simp [K]
  let E := Homeomorph.piCongrLeft (Y := fun v => Moduli (g v) (n v)) e
  let H := IsOrbifoldAtlas.pi fun i =>
    exists_moduliAtlas.choose_spec.choose_spec.choose (g (e i)) (n (e i))
  refine ⟨K, inferInstance, inferInstance, _, (H.enlarge K).mapHomeomorph E, fun C => ?_, ?_⟩
  · change Nat.card K * ∏ i, _ = _
    rw [hK, ← e.prod_comp]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => hw _ _ _)
  · have hP := IsOrbifoldAtlas.integratesCrossProducts_integral_pi fun i =>
      exists_moduliAtlas.choose_spec.choose_spec.choose (g (e i)) (n (e i))
    simp only [hI] at hP
    refine (H.integral_mapHomeomorph_enlarge E ((H.enlarge K).mapHomeomorph E)).trans ?_
    rw [hK, (DeligneMumford.existsUnique_productIntegral _ _).unique hP
      (DeligneMumford.existsUnique_productIntegral _ _).choose_spec.1]
    rfl

/-- The **relabellings** permute the curves of a family and give new numbers to their marked
points. -/
def IsRelabelling (f : (∀ v, Moduli (g v) (n v)) → ∀ v, Moduli (g' v) (n' v)) : Prop :=
  ∃ (τ : V ≃ V') (hg : ∀ v, g v = g' (τ v)) (σ : ∀ v, Fin (n v) ≃ Fin (n' (τ v))),
    ∀ x v, f x (τ v) = relabelModuli (hg v) (σ v) (x v)

namespace IsRelabelling

variable {f : (∀ v, Moduli (g v) (n v)) → ∀ v, Moduli (g' v) (n' v)} (hf : IsRelabelling f)

include hf

/-- Relabellings are homeomorphisms. -/
theorem isHomeomorph : IsHomeomorph f := by
  obtain ⟨τ, hg, σ, h⟩ := hf
  obtain rfl : f = Homeomorph.piCongr τ fun v => relabelModuli (hg v) (σ v) := by
    refine funext fun x => funext (τ.surjective.forall.2 fun v => ?_)
    rw [h]
    exact (Equiv.piCongr_apply_apply (Z := fun w => Moduli (g' w) (n' w)) τ
      (fun v => (relabelModuli (hg v) (σ v)).toEquiv) x v).symm
  exact Homeomorph.isHomeomorph _

/-- Relabellings keep the dimension. -/
theorem sum_dim_eq : ∑ i, (3 * g (e i) + n (e i) - 3) = ∑ i, (3 * g' (e' i) + n' (e' i) - 3) := by
  obtain ⟨τ, hg, σ, -⟩ := hf
  refine Fintype.sum_equiv ((e.trans τ).trans e'.symm) _ _ fun i => ?_
  simp [hg, Fin.equiv_iff_eq.1 ⟨σ (e i)⟩]

/-- **Relabellings lift to the charts.** -/
theorem exists_isLift (x : ∀ v, Moduli (g v) (n v)) :
    ∃ φ, (familyChart e g n x).IsLift (familyChart e' g' n' (f x)) f φ := by
  obtain ⟨τ, hg, σ, h⟩ := hf
  have h w : ∃ (i : Fin N) (hg : g (e i) = g' w) (σ : Fin (n (e i)) ≃ Fin (n' w)),
      ∀ x, f x w = relabelModuli hg σ (x (e i)) := by
    obtain ⟨i, rfl⟩ := (e.trans τ).surjective w
    exact ⟨i, hg _, σ _, fun x => h x _⟩
  let E := Homeomorph.piCongrLeft (Y := fun v => Moduli (g v) (n v)) e
  let E' := Homeomorph.piCongrLeft (Y := fun v => Moduli (g' v) (n' v)) e'
  have hE x i : E x (e i) = x i :=
    Equiv.piCongrLeft_apply_apply (fun v => Moduli (g v) (n v)) e x i
  obtain ⟨φ, hφ⟩ := OrbifoldChart.exists_isLift_pi (c := fun i => moduliChart _ _ (x (e i)))
    (c' := fun i => moduliChart _ _ (f x (e' i))) (F := fun y => E'.symm (f (E y))) fun i => by
      obtain ⟨i', hg, σ, h⟩ := h (e' i)
      obtain ⟨φ, hφ⟩ :=
        exists_moduliAtlas.choose_spec.choose_spec.choose_spec.2.2 hg σ (x (e i'))
      rw [← h] at hφ
      exact ⟨i', _, φ, hφ, fun y => (h (E y)).trans (congrArg _ (hE y i'))⟩
  exact ⟨φ, hφ.map_zero, hφ.differentiableAt, hφ.apply_eq.mono fun v hv =>
    (congrArg E' hv).trans (E'.apply_symm_apply _)⟩

end IsRelabelling

section Glued

variable {I : Type} [Finite I] {V : I → Type} [∀ i, Fintype (V i)] {N : I → ℕ}
  (e : ∀ i, Fin (N i) ≃ V i) {g n : ∀ i, V i → ℕ} (hs : ∀ i v, 2 < 2 * g i v + n i v) {F : Type 1}
  [TopologicalSpace F] [T2Space F] [CompactSpace F] {q : ∀ i, C(∀ v, Moduli (g i v) (n i v), F)}
  (hqo : ∀ i, IsOpenMap (q i)) (hsurj : ∀ p, ∃ i x, q i x = p) {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Finite (G i)] [∀ i, MulAction (G i) (∀ v, Moduli (g i v) (n i v))]
  (hq : ∀ i x y, q i x = q i y ↔ ∃ s : G i, s • x = y) {a : F → ℕ} {m : I → ℕ} (hm : ∀ i, m i ≠ 0)
  (ha : ∀ i (C : ∀ v, StableNodalCurve (g i v) (n i v)), a (q i fun v => .mk (C v)) =
    Nat.card (stabilizer (G i) (fun v => Moduli.mk (C v))) *
      (m i * ∏ v, Nat.card (automorphisms (C v))))

include hs hqo hsurj hq hm ha

/-- **Integration over a space glued from families of curves** exists and is unique. -/
theorem existsUnique_isGluedIntegral
    (hG : ∀ i (s : G i), IsRelabelling fun x : ∀ v, Moduli (g i v) (n i v) => s • x)
    (hij : ∀ i j x y, q i x = q j y → ∃ f, IsRelabelling f ∧ ∀ x, q j (f x) = q i x) :
    ∃! J : ComplexCohomology F →ₗ[ℂ] ℂ,
      IsGluedIntegral (fun i => familyChart (e i) (g i) (n i)) q a J := by
  choose K _ _ weight h hw _ using fun i => exists_isOrbifoldAtlas (e i) (hs i) (hm i)
  have := fun i v => connectedSpace_moduli (hs i v)
  have := fun i => ContinuousConstSMul.mk fun s : G i => (hG i s).isHomeomorph.continuous
  refine FixedMaps.existsUnique_isGluedIntegral
    (chart := fun i x => (familyChart (e i) (g i) (n i) x).enlarge (K i)) h
    (fun i s x => ((hG i s).exists_isLift (e i) (e i) x).imp fun _ hφ => ⟨hφ.1, hφ.2, hφ.3⟩)
    hqo hsurj hq (fun i x => ?_) fun i j x y hxy => ?_
  · obtain ⟨C, rfl⟩ : ∃ C : ∀ v, StableNodalCurve (g i v) (n i v), (fun v => Moduli.mk (C v)) = x :=
      ⟨fun v => (x v).out, funext fun v => Quot.out_eq _⟩
    rw [ha, hw]
  · obtain ⟨f, hf, hqf⟩ := hij i j x y hxy
    exact ⟨hf.sum_dim_eq (e i) (e j), f, hf.isHomeomorph.surjective, fun x =>
      ⟨hqf x, (hf.exists_isLift (e i) (e j) x).imp fun _ hφ => ⟨hφ.1, hφ.2, hφ.3⟩⟩⟩

/-- **The integral over a space glued from families of curves** is a sum over the graphs. -/
theorem isGluedIntegral_apply_eq {J : ComplexCohomology F →ₗ[ℂ] ℂ}
    (hJ : IsGluedIntegral (fun i => familyChart (e i) (g i) (n i)) q a J)
    (z : ComplexCohomology F) : J z =
      ∑ᶠ i, (Nat.card {j // ∃ x y, q i x = q j y} * Nat.card (G i) * m i : ℂ)⁻¹ *
        integral (e i) (g i) (n i) (ComplexCohomology.pullback (q i) z) := by
  choose K _ _ weight h hw hI using fun i => exists_isOrbifoldAtlas (e i) (hs i) (hm i)
  have := fun i v => connectedSpace_moduli (hs i v)
  refine (IsGluedIntegral.apply_eq
    (chart := fun i x => (familyChart (e i) (g i) (n i) x).enlarge (K i)) hJ h hqo hsurj hq
    (fun i x => ?_) z).trans (finsum_congr fun i => ?_)
  · obtain ⟨C, rfl⟩ : ∃ C : ∀ v, StableNodalCurve (g i v) (n i v), (fun v => Moduli.mk (C v)) = x :=
      ⟨fun v => (x v).out, funext fun v => Quot.out_eq _⟩
    rw [ha, hw]
  · rw [hI, mul_inv _ (m i : ℂ), mul_assoc]
    rfl

end Glued

end GromovWitten.CurveGraph
