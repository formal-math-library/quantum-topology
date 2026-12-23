/-
Kuperberg's invariant and the Hennings invariant of the Drinfeld double, from a framed Heegaard
diagram and a link diagram with matching numbers.
-/
import Canon.Lemmas.Kuperberg.ExistsIntegrals
import Canon.Lemmas.Kuperberg.ObjectBridge
import Canon.Lemmas.Manifold.FramingHomotopy
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.Bracket
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.HenningsValue

/-!
# The two invariants from matching diagrams

The theorem of Chang and Cui compares Kuperberg's invariant of a framed 3-manifold, computed from
`H`, with the Hennings invariant computed from the Drinfeld double of `H`. It is enough to find, for
every closed connected 3-manifold, one framed Heegaard diagram and one surgery link whose numbers
match: the circles of the Heegaard diagram run through the overpasses and through the underpasses of
the components of the link. Then the contraction of the Heegaard diagram is the bead sum of the
link, up to a power of `β b`.

## Main results

* `FurtherProofs.KuperbergHennings.HasMatchingDiagrams`: the condition on the manifold.
* `FurtherProofs.KuperbergHennings.exists_isFramedValue_and_isValue_of_hasMatchingDiagrams`: the
  theorem, from this condition.
-/

open scoped Manifold ContDiff TensorProduct
open HopfAlgebra WithConv Metric

noncomputable section

universe u w x

namespace FurtherProofs.KuperbergHennings

open Hopf Hopf.DrinfeldDouble Kuperberg

section Contraction

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]
  {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- With as many lower as upper circles the contraction does not depend on the normalised pair of
integrals. -/
theorem framedContraction_eq_of_length_eq (b : Module.Basis ι k H) (P Q : IntegralPair k H)
    {lower upper : List (ℤ × List X)} (h : lower.length = upper.length) (n t : X → ℤ) :
    framedContraction b P lower upper n t = framedContraction b Q lower upper n t := by
  obtain ⟨c, hc, -, -, hμ, he⟩ := Q.exists_scale P
  have h1 : ∀ (d : k) (l : List (ℤ × List X)) (g : ℤ × List X → k),
      (l.map fun x => d * g x).prod = d ^ l.length * (l.map g).prod := fun d l g => by
    rw [List.prod_map_mul, List.map_const', List.prod_replicate]
  unfold framedContraction contraction
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 := h1 c⁻¹ lower fun x => (x.2.map fun x => toConv (b.coord (a x))).prod
    (twistedCointegral Q x.1)
  have h3 := h1 c upper fun x => twistedIntegral Q x.1
    (x.2.map fun x => crossingMap Q (n x) (t x) (b (a x))).prod
  have h4 : ∀ n t, crossingMap P n t = crossingMap Q n t := fun n t => by
    rw [crossingMap, crossingMap, tiltPow_eq P Q]
  have h5 : c⁻¹ ^ upper.length * c ^ upper.length = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hc, one_pow]
  simp only [circleWeight, List.map_map, Function.comp_def, hμ, he, h4, map_smul, smul_eq_mul,
    LinearMap.smul_apply] at h2 h3 ⊢
  rw [h2, h3, h, mul_mul_mul_comm, h5, one_mul]

end Contraction

section Bracket

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {ι : Type*} [Fintype ι] {m n : ℕ}

/-- The bead sum of a multiple of a linear form. -/
theorem bracket_smul (r : k) (lam : A →ₗ[k] k) (G : Aˣ) (s t : ι → A) (pos : Fin m → Bool)
    (W : Fin n → ℤ) (code : Fin n → List (Fin m × Bool × ℤ)) :
    Hennings.bracket (r • lam) G s t pos W code =
      r ^ n * Hennings.bracket lam G s t pos W code := by
  simp [Hennings.bracket, Finset.prod_mul_distrib, Finset.mul_sum]

end Bracket

section Value

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]
  {M : Type x} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
  {o o' : Manifold.Orientation (𝓡∂ 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡∂ 3) p} {n m : ℕ}
  {H₁ H₂ : Set M} {α γ : Fin n → Circle → M} {lower upper : Fin n → ℝ × List (Fin m)}
  {N T : Fin m → ℤ}

/-- The scalar of a framed diagram which presents the framing. -/
theorem isFramedValue_framedContraction {ι : Type*} [Fintype ι] (b : Module.Basis ι k H)
    (P : IntegralPair k H) (hF : Manifold.IsFraming o F)
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α γ lower upper N T)
    (hpres : Integrals.IsFramedValue.IsPresented o F H₁ H₂ α γ) (el mu : Fin n → ℤ)
    (hel : ∀ i, (el i : ℝ) - 1 / 2 = (lower i).1) (hmu : ∀ i, (mu i : ℝ) - 1 / 2 = -(upper i).1)
    (Q : Integrals (Hopf.fgObject k H).X) :
    Q.IsFramedValue k o F (framedContraction b P (List.ofFn fun i => (el i, (lower i).2))
      (List.ofFn fun i => (mu i, (upper i).2)) (fun x => N x + 1) T) := by
  obtain ⟨P', hμ, he⟩ := Q.exists_integralPair
  refine Integrals.isFramedValue_iff.2 ⟨F, n, H₁, H₂, α, γ, .refl hF, hpres,
    Integrals.isDiagramValue_iff.2 ⟨inferInstance, inferInstance, m, lower, upper, N, T, hcode, ?_⟩⟩
  have hH := isHeegaardCode_of_isFramedHeegaardCode hcode
  rw [Integrals.isCodeValue_fg_iff hμ he b lower upper N T hH.count_lower hH.count_upper]
  exact ⟨el, mu, hel, hmu, framedContraction_eq_of_length_eq b P P' (by simp) _ _⟩

variable {v : DrinfeldDouble k H} {G : (DrinfeldDouble k H)ˣ} {β : Dual k H} {d : H}

variable (o o') in
/-- A framed Heegaard diagram of the manifold `M` with the orientation `o`, which presents a
framing of it, and a plane diagram of a surgery link of `M` with the orientation `o'`, with matching
numbers. The link diagram has `n` components, each of which is passed under first and over
afterwards, from its base point on; its overpasses are the crossings of the lower circle with the
same index, its underpasses those of the upper circle, in the opposite order. -/
def HasMatchingDiagrams : Prop :=
  ∃ F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡∂ 3) p, Manifold.IsFraming o F ∧
  ∃ (n m : ℕ) (H₁ H₂ : Set M) (α γ : Fin n → Circle → M) (N T : Fin m → ℤ) (W : Fin n → ℤ)
    (U O : Fin n → List (Fin m × ℤ)),
    IsFramedHeegaardCode o F H₁ H₂ α γ
      (fun i => ((W i : ℝ) / 2, ((O i).map Prod.fst).reverse))
      (fun i => ((W i : ℝ) / 2, ((U i).map Prod.fst).reverse)) N T ∧
    Integrals.IsFramedValue.IsPresented o F H₁ H₂ α γ ∧
  ∃ (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (D : Diagram.PlaneDiagram n) (b : Fin n → ℝ) (pos : Fin m → Bool),
    Kirby.IsSurgery L M o' ∧ L.toLink.IsotopicB K.toSphere ∧ D.IsProjectionOf K ∧
      (∀ i, D.selfWrithe i = L.framing i) ∧
      Hennings.IsRotationalGaussCode D b pos W (fun i =>
        ((U i).map fun p => (p.1, false, p.2)) ++ (O i).map fun p => (p.1, true, p.2)) ∧
      (∀ i, Odd (W i)) ∧
      ∃ c c' s s' : Fin n → ℤ, ∀ i j x h h', (x, h) ∈ O i → (x, h') ∈ U j →
        N x + 1 = h' - h + (if pos x then 1 else 0) + 2 * (c i + c' j) ∧ T x = s i + s' j

/-- The two invariants of a manifold with a framed Heegaard diagram and a link diagram whose numbers
match. -/
theorem exists_value_of_matching_diagrams (hv : IsRibbonElement k (rMatrix k H) v)
    (hG : (G : DrinfeldDouble k H) = balancingElement k (rMatrix k H) v)
    (hβ : IsGroupLikeElem k β) (hd : IsGroupLikeElem k d)
    (hGβ : (G : DrinfeldDouble k H) = inl k H β * inr k H d) {κ : Type*} [Fintype κ]
    {s t : κ → DrinfeldDouble k H} (hst : rMatrix k H = ∑ j, s j ⊗ₜ[k] t j) (P : IntegralPair k H)
    (hF : Manifold.IsFraming o F) (hcode : IsFramedHeegaardCode o F H₁ H₂ α γ lower upper N T)
    (hpres : Integrals.IsFramedValue.IsPresented o F H₁ H₂ α γ)
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hL : Kirby.IsSurgery L M o')
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D : Diagram.PlaneDiagram n} (hLK : L.toLink.IsotopicB K.toSphere) (hD : D.IsProjectionOf K)
    (hw : ∀ i, D.selfWrithe i = L.framing i) {b : Fin n → ℝ} {pos : Fin m → Bool} {W : Fin n → ℤ}
    {U O : Fin n → List (Fin m × ℤ)}
    (hread : Hennings.IsRotationalGaussCode D b pos W fun i =>
      ((U i).map fun p => (p.1, false, p.2)) ++ (O i).map fun p => (p.1, true, p.2))
    (hW : ∀ i, Odd (W i)) (hlower : ∀ i, lower i = ((W i : ℝ) / 2, ((O i).map Prod.fst).reverse))
    (hupper : ∀ i, upper i = ((W i : ℝ) / 2, ((U i).map Prod.fst).reverse)) (c s' c' t' : Fin n → ℤ)
    (hN : ∀ i j x ho hu, (x, ho) ∈ O i → (x, hu) ∈ U j →
      N x + 1 = hu - ho + (if pos x then 1 else 0) + 2 * (c i + c' j) ∧ T x = s' i + t' j) :
    ∃ (z : k) (r : ℤ), (∀ Q : Integrals (Hopf.fgObject k H).X, Q.IsFramedValue k o F z) ∧
      ∀ z' : k, Hennings.IsValue (ribbonIntegral P (β d)) G s t v M o' z' ↔ z' = β d ^ r * z := by
  choose a ha using hW
  have hq := (pow_four_mul_dualPhase_phaseElement P hv hβ hd (hG.symm.trans hGβ)).1
  have hβd : β d ≠ 0 := fun h => by simp [h] at hq
  have hH := isHeegaardCode_of_isFramedHeegaardCode hcode
  let e := Module.finBasis k H
  have hcount : ∀ (x : Fin m) (o : Bool), ∑ i, (((U i).map fun p => (p.1, false, p.2)) ++
      (O i).map fun p => (p.1, true, p.2)).countP (fun p => p.1 = x ∧ p.2.1 = o) = 1 := by
    obtain ⟨θ, pt, par, -, hinj, hrange, hpar, -⟩ := hread
    intro x o
    classical
    simpa using Hennings.sum_countP_passages hinj hrange hpar x o
  obtain ⟨r, hr⟩ := exists_bracket_eq_zpow_mul_framedContraction e P hv hG hβ hd hGβ hst pos W U O
    hcount (fun i => 1 + a i) (fun i => -a i) (fun i => by rw [ha i]; ring)
    (fun i => by rw [ha i]; ring) (fun x => N x + 1) T c s' c' t' hN
  have hG' : balancingElement k (rMatrix k H) v = inl k H β * inr k H d := hG.symm.trans hGβ
  have h1 := ribbonIntegral_ribbon P hv hβ hd hG'
  have h2 := ribbonIntegral_inverse_ribbon P hv hβ hd hG'
  let p := ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia
  let q := ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia
  refine ⟨framedContraction e P (List.ofFn fun i => (1 + a i, (lower i).2))
    (List.ofFn fun i => (-a i, (upper i).2)) (fun x => N x + 1) T, -3 * p + 3 * q + -2 * n + r,
    isFramedValue_framedContraction e P hF hcode hpres (fun i => 1 + a i)
    (fun i => -a i) (fun i => ?_) (fun i => ?_), isValue_iff_eq hL ?_⟩
  · rw [hlower, ha]
    push_cast
    ring
  · rw [hupper, ha]
    push_cast
    ring
  · refine ⟨inferInstance, hst ▸ hv, hst ▸ hG, ⟨K, D, b, m, pos, W, _, hLK, hD, hw, hread, ?_⟩,
      ?_, ?_⟩
    · rw [h1, h2, ribbonIntegral, bracket_smul, hr]
      have h3 : ∀ (j : ℤ) (l : ℕ), (β d ^ j) ^ l = β d ^ (j * l) := fun j l => by
        rw [← zpow_natCast, ← zpow_mul]
      rw [h3, h3, h3, ← zpow_neg, ← zpow_neg, zpow_add₀ hβd, zpow_add₀ hβd, zpow_add₀ hβd,
        neg_mul_eq_neg_mul, neg_mul_eq_neg_mul, neg_neg]
      simp only [hlower, hupper]
      ring
    · exact (isRightIntegralOn_doubleIntegral P).smul _
    · rw [h1, h2, ← zpow_add₀ hβd]
      exact zpow_ne_zero _ hβd

/-- The theorem for one manifold with matching diagrams. -/
theorem HasMatchingDiagrams.exists_isFramedValue (h : HasMatchingDiagrams (M := M) o o')
    (hv : IsRibbonElement k (rMatrix k H) v)
    (hG : (G : DrinfeldDouble k H) = balancingElement k (rMatrix k H) v)
    (hβ : IsGroupLikeElem k β) (hd : IsGroupLikeElem k d)
    (hGβ : (G : DrinfeldDouble k H) = inl k H β * inr k H d) {κ : Type*} [Fintype κ]
    {s t : κ → DrinfeldDouble k H} (hst : rMatrix k H = ∑ j, s j ⊗ₜ[k] t j) (P : IntegralPair k H) :
    ∃ F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡∂ 3) p,
      Manifold.IsFraming o F ∧ ∃ (z : k) (r : ℤ),
        (∀ Q : Integrals (Hopf.fgObject k H).X, Q.IsFramedValue k o F z) ∧
        ∀ z' : k, Hennings.IsValue (ribbonIntegral P (β d)) G s t v M o' z' ↔ z' = β d ^ r * z := by
  obtain ⟨F, hF, n, m, H₁, H₂, α, γ, N, T, W, U, O, hcode, hpres, L, K, D, b, pos, hL, hLK, hD, hw,
    hread, hW, c, c', s', t', hN⟩ := h
  exact ⟨F, hF, exists_value_of_matching_diagrams hv hG hβ hd hGβ hst P hF hcode hpres hL hLK hD hw
    hread hW (fun _ => rfl) (fun _ => rfl) c s' c' t' fun i j x ho hu h1 h2 => hN i j x ho hu h1 h2⟩

end Value

/-- The theorem of Chang and Cui, when every closed connected 3-manifold has matching diagrams. -/
theorem exists_isFramedValue_and_isValue_of_hasMatchingDiagrams (rev : Bool)
    (h : ∀ (M : Type x) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] (o o' : Manifold.Orientation (𝓡∂ 3) M),
      (bif rev then o.Reverses o' id else o.Preserves o' id) → HasMatchingDiagrams o o')
    (k : Type u) [Field k] (H : Type u) [Ring H] [HopfAlgebra k H] [Module.Finite k H] :
    Hopf.IsFactorizable k (Hopf.DrinfeldDouble.rMatrix k H) ∧
      Nonempty (Integrals (Hopf.fgObject k H).X) ∧
      ∀ v : Hopf.DrinfeldDouble k H,
        Hopf.IsRibbonElement k (Hopf.DrinfeldDouble.rMatrix k H) v →
        ∃ (G : (Hopf.DrinfeldDouble k H)ˣ) (β : Hopf.Dual k H) (b : H),
          (G : Hopf.DrinfeldDouble k H) =
              Hopf.balancingElement k (Hopf.DrinfeldDouble.rMatrix k H) v ∧
            IsGroupLikeElem k β ∧ IsGroupLikeElem k b ∧
            (G : Hopf.DrinfeldDouble k H) = β ⊗ₜ[k] b ∧
          ((∃ lam : Hopf.DrinfeldDouble k H →ₗ[k] k,
              Hopf.IsRightIntegralOn k lam ∧ lam v * lam (Ring.inverse v) = 1) →
            ∃ lam : Hopf.DrinfeldDouble k H →ₗ[k] k,
              Hopf.IsRightIntegralOn k lam ∧ lam v * lam (Ring.inverse v) = 1 ∧
              ∀ (ι : Type w) [Fintype ι] (s t : ι → Hopf.DrinfeldDouble k H),
                Hopf.DrinfeldDouble.rMatrix k H = ∑ j, s j ⊗ₜ[k] t j →
              ∀ (M : Type x) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
                [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
                [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
                (o o' : Manifold.Orientation (𝓡∂ 3) M),
                (bif rev then o.Reverses o' id else o.Preserves o' id) →
                ∃ F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡∂ 3) p,
                  Manifold.IsFraming o F ∧
                    ∃ (z : k) (m : ℤ),
                      (∀ Q : Integrals (Hopf.fgObject k H).X, Q.IsFramedValue k o F z) ∧
                      ∀ z' : k, Hennings.IsValue lam G s t v M o' z' ↔ z' = β b ^ m * z) := by
  refine ⟨isFactorizable_rMatrix k H, nonempty_integrals k H, fun v hv => ?_⟩
  obtain ⟨β, b, hβ, hb, hG⟩ := exists_balancingElement_eq_inl_mul_inr hv
  have hp := hv.isPivotalElem_balancingElement
  refine ⟨⟨_, _, hp.mul_antipode_cancel, hp.antipode_mul_cancel⟩, β, b, rfl, hβ, hb,
    hG.trans (inl_mul_inr k H β b), fun _ => ?_⟩
  obtain ⟨P⟩ := nonempty_integralPair (k := k) (H := H)
  refine ⟨ribbonIntegral P (β b), (isRightIntegralOn_doubleIntegral P).smul _, ?_,
    fun ι _ s t hst M _ _ _ _ _ _ _ _ o o' ho =>
      (h M o o' ho).exists_isFramedValue hv rfl hβ hb hG hst P⟩
  rw [ribbonIntegral_ribbon P hv hβ hb hG, ribbonIntegral_inverse_ribbon P hv hβ hb hG,
    ← zpow_add₀ (ne_zero_of_balancingElement_eq hv hβ hb hG), add_neg_cancel, zpow_zero]

end FurtherProofs.KuperbergHennings
