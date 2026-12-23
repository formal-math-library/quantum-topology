/-
Lemmas only: the differences of systems for tamed paths of a placed diagram.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.Proofs.NeckSystems
import Canon.Lemmas.FloerApplications.Signs.Transport.TamedPaths
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.RatioTwist
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.TamedBridge
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisationOne
import Canon.Lemmas.FloerAnalysis.Flavours.SignedLevels

/-!
# Differences of systems for tamed paths

On a placed diagram with one basepoint every periodic domain has a dual map to the circle and is,
up to a constant, the domain of a class at each generator.  So two systems of orientations for all
tamed paths have one difference on a non-empty set of joined generators, differences multiply, and
systems with difference one differ by signs of the generators, so give isomorphic homology
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
§3.6).

## Main results

* `FloerTheory.Differences.existsUnique_hasTamedDifference`: the difference.
* `FloerTheory.Differences.nonempty_levelHomology_equiv_of_difference_one`: the homology.
-/

open Set Function Manifold3 HeegaardFloer HeegaardFloer.HasChernPairing HeegaardFloer.WhitneyPath
  FloerAnalysis FloerAnalysis.Orientation FloerAnalysis.Degeneration
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FloerTheory.Differences

variable {M : Type} [TopologicalSpace M]

/-- Differences multiply along three systems. -/
theorem hasTamedDifference_trans {P : PlacedSet M} {õ õ' õ'' : TamedOrientations P.diagram}
    {a δ : C(M, Circle) →* ℤˣ} (h : HasTamedDifference P õ õ' a)
    (h' : HasTamedDifference P õ' õ'' δ) : HasTamedDifference P õ õ'' (δ * a) :=
  fun x hx φ T θ hc hT hθ J r hJ hr b hb => by
    rw [h' x hx φ T θ hc hT hθ J r hJ hr b hb, h x hx φ T θ hc hT hθ J r hJ hr b hb,
      MonoidHom.mul_apply, Units.val_mul, mul_assoc]

/-- Differences from one system cancel. -/
theorem hasTamedDifference_cancel {P : PlacedSet M} {õ õ' õ'' : TamedOrientations P.diagram}
    {a δ : C(M, Circle) →* ℤˣ} (h : HasTamedDifference P õ õ' a)
    (h' : HasTamedDifference P õ õ'' (δ * a)) : HasTamedDifference P õ' õ'' δ :=
  fun x hx φ T θ hc hT hθ J r hJ hr b hb => by
    rw [h' x hx φ T θ hc hT hθ J r hJ hr b hb, h x hx φ T θ hc hT hθ J r hJ hr b hb,
      MonoidHom.mul_apply, Units.val_mul, mul_assoc]

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
include o

/-- **Duality on a placed surface**: every map has a periodic domain dual to it, every periodic
domain has a dual map, two domains dual to one map differ by a constant and duality multiplies. -/
theorem exists_dualDomains {S : Type} [TopologicalSpace S] {d g k : ℕ} (hk : k = 1)
    (e : g + k - 1 = d) {a b : Fin d → Circle → S} {ι : S → M} {H₁ H₂ : Set M} {v : Fin k → S}
    (hι : Topology.IsEmbedding ι) (hrange : range ι = H₁ ∩ H₂)
    (hD : IsPointedHeegaardDiagram g k H₁ H₂ (fun i => ι ∘ a (Fin.cast e i))
      (fun i => ι ∘ b (Fin.cast e i)) (ι ∘ v)) :
    (∀ θ : C(M, Circle), ∃ T : M → ℤ,
      IsPeriodicDomain univ (circleSet a) (circleSet b) ∅ (T ∘ ι) ∧ (∀ m, T (ι (v m)) = 0) ∧
      IsDual H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) T fun y => (θ y : ℂ)) ∧
    (∀ f : S → ℤ, IsPeriodicDomain univ (circleSet a) (circleSet b) ∅ f →
      ∃ (T : M → ℤ) (θ : C(M, Circle)), (∀ p, T (ι p) = f p) ∧
        IsDual H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) T fun y => (θ y : ℂ)) ∧
    (∀ (T T' : M → ℤ) (θ : C(M, Circle)),
      IsDual H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) T (fun y => (θ y : ℂ)) →
      IsDual H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) T' (fun y => (θ y : ℂ)) →
      ∃ n : ℤ, ∀ p ∈ offCurves (range ∘ a) (range ∘ b), T' (ι p) = T (ι p) + n) ∧
    ∀ (T T' : M → ℤ) (θ θ' : C(M, Circle)),
      IsDual H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) T (fun y => (θ y : ℂ)) →
      IsDual H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) T' (fun y => (θ' y : ℂ)) →
      IsDual H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) (fun y => T y + T' y)
        fun y => ((θ * θ') y : ℂ) := by
  subst hk e
  refine ⟨fun θ => ?_, fun f hf => ?_, fun T T' θ h h' => ?_,
    fun T T' θ θ' h h' => isDual_mul o hD h h'⟩
  · obtain ⟨T, hT, hd⟩ := exists_isPeriodicDomain_isDual o hD θ
    refine ⟨T, IsPeriodicDomain.comp hι ?_, fun m => ?_, hd⟩
    · rw [image_univ, hrange, ← circleSet_comp, ← circleSet_comp, image_empty]
      exact hT.mono (empty_subset _)
    · rw [Subsingleton.elim m 0]
      exact hT.2.1 _ rfl
  · have he : extend ι f 0 ∘ ι = f := funext fun p => hι.injective.extend_apply f 0 p
    have h := Diag.isPeriodicDomain_image hι (φ := extend ι f 0) (by rw [he]; exact hf)
    rw [image_univ, hrange, ← circleSet_comp, ← circleSet_comp] at h
    obtain ⟨θ, hθ⟩ := exists_isDual_of_isPeriodicDomain o hD h
    exact ⟨_, θ, congrFun he, hθ⟩
  · obtain ⟨n, hn⟩ := exists_eq_add_of_isDual hD h h'
    refine ⟨n, fun p hp => hn _ ⟨hrange ▸ mem_range_self p, ?_⟩⟩
    rw [circleSet_comp, circleSet_comp, ← image_union, hι.injective.mem_set_image]
    exact fun hq => hp hq

variable {P : PlacedSet M} (hk : P.diagram.k = 1) (hι : Topology.IsEmbedding P.map)
  (hrange : range P.map = P.lowerBody ∩ P.upperBody)
  (hD : IsPointedHeegaardDiagram P.diagram.genus P.diagram.k P.lowerBody P.upperBody
    (fun i => P.map ∘ P.diagram.lower (Fin.cast P.diagram.genus_add_k_sub_one i))
    (fun i => P.map ∘ P.diagram.upper (Fin.cast P.diagram.genus_add_k_sub_one i))
    (P.map ∘ P.diagram.w))
  (hjoin : ∀ x ∈ P.gens, ∀ y ∈ P.gens, Nonempty (Cls P.diagram.lower P.diagram.upper x y))
include hk hι hrange hD hjoin

/-- **The key of the torsor**: at a non-empty set of joined generators each map has a compared
class with a dual domain, and the character of any two systems at any loop with a dual domain is
its value there; it multiplies in the map. -/
theorem exists_torsorKey (õ õ' : TamedOrientations P.diagram) {x₀ : P.diagram.Generator}
    (hx₀ : x₀ ∈ P.gens) :
    ∃ δ : C(M, Circle) →* ℤˣ,
      (∀ x ∈ P.gens, ∀ (ψ : Cls P.diagram.lower P.diagram.upper x x) (T : M → ℤ)
        (θ : C(M, Circle)) (f : P.diagram.Surface → ℤ),
        IsDomain (range ∘ P.diagram.lower) (range ∘ P.diagram.upper) ψ f →
        (∀ p ∈ offCurves (range ∘ P.diagram.lower) (range ∘ P.diagram.upper), f p = T (P.map p)) →
        IsDual P.lowerBody P.upperBody (fun i => P.map ∘ P.diagram.lower i)
          (fun i => P.map ∘ P.diagram.upper i) T (fun y => (θ y : ℂ)) →
          HasSignRatio õ õ' ψ (δ θ)) ∧
      ∀ δ₁, HasTamedDifference P õ õ' δ₁ → δ₁ = δ := by
  obtain ⟨hdual, -, huniq, hmulT⟩ :=
    exists_dualDomains o hk P.diagram.genus_add_k_sub_one hι hrange hD
  choose T hTp hTw hTd using hdual
  obtain ⟨χ, hχ, hχm, hχc⟩ := SignedStages.exists_tamedRatioCharacter õ õ'
  -- a compared class at `x₀` for each map
  have hreal : ∀ θ, ∃ (φ : Cls P.diagram.lower P.diagram.upper x₀ x₀) (c : ℤ),
      ((∀ m, IsClassMultiplicity (range ∘ P.diagram.lower) (range ∘ P.diagram.upper)
        (P.diagram.w m) φ 0) ∨ P.diagram.genus = 1) ∧
      IsDomain (range ∘ P.diagram.lower) (range ∘ P.diagram.upper) φ
        fun p => T θ (P.map p) + c := by
    intro θ
    rcases Nat.lt_or_ge P.diagram.d 2 with hd | hd
    · have := P.diagram.d_pos
      have := P.diagram.genus_add_k_sub_one
      obtain ⟨φ, c, hφ⟩ := PointedDiagram.exists_isDomain_add_of_isPeriodicDomain
        (D := P.diagram) (by omega) x₀.2 (hTp θ)
      exact ⟨φ, c, Or.inr (by omega), hφ⟩
    · obtain ⟨φ, hφ⟩ := PointedDiagram.exists_isDomain_of_isPeriodicDomain hd x₀ (hTp θ)
      refine ⟨φ, 0, Or.inl fun m => ?_, by simpa only [add_zero, Function.comp_def] using hφ⟩
      exact ((hφ _ (P.diagram.w_notMem m)) 0).2 (hTw θ m).symm
  choose φ c hφc hφd using hreal
  have key : ∀ x ∈ P.gens, ∀ (ψ : Cls P.diagram.lower P.diagram.upper x x) (Q : M → ℤ)
      (θ : C(M, Circle)) (f : P.diagram.Surface → ℤ) (k : ℤ),
      IsDomain (range ∘ P.diagram.lower) (range ∘ P.diagram.upper) ψ f →
      (∀ p ∈ offCurves (range ∘ P.diagram.lower) (range ∘ P.diagram.upper),
        f p = Q (P.map p) + k) →
      IsDual P.lowerBody P.upperBody (fun i => P.map ∘ P.diagram.lower i)
        (fun i => P.map ∘ P.diagram.upper i) Q (fun y => (θ y : ℂ)) →
        χ (x := x) (y := x) ψ = χ (x := x₀) (y := x₀) (φ θ) := by
    intro x hx ψ Q θ f k hf he hQ
    obtain ⟨n, hn⟩ := huniq _ _ θ (hTd θ) hQ
    obtain ⟨η⟩ := hjoin x hx x₀ hx₀
    obtain ⟨η', -, -, hη', -⟩ := exists_inverse_class P.diagram.isCurveFamily_lower
      P.diagram.isCurveFamily_upper P.diagram.crosses x.2 x₀.2 η
    obtain ⟨u, hu⟩ := exists_isDomain η
    have hrefl : χ (x := x) (y := x)
        ((classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _)) = 1 := by
      have h := hχm (x := x) (y := x) (z := x)
        ((classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _))
        ((classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _))
      rw [(juxtapose_refl x.2 x.2 _).1] at h
      exact mul_eq_left.1 h.symm
    have hee : χ η * χ η' = 1 := by
      rw [← hχm, ← hrefl]
      exact hχc (x := x) (y := x) _ _ 0 (u + -u) 0 (FarFloer.Signs.isDomain_refl x.2)
        (isDomain_juxtapose x.2 x₀.2 x.2 hu (hη' u hu)) fun q _ => by simp
    have hloop := hχc (x := x) (y := x) (juxtapose (juxtapose η (φ θ)) η') ψ _ f (k + n - c θ)
      (isDomain_juxtapose x.2 x₀.2 x.2 (isDomain_juxtapose x.2 x₀.2 x₀.2 hu (hφd θ)) (hη' u hu))
      hf fun q hq => by
        simp only [Pi.add_apply, Pi.neg_apply, he q hq, hn q hq]
        ring
    rw [hloop, hχm, hχm, mul_right_comm, hee, one_mul]
  let δ : C(M, Circle) →* ℤˣ := MonoidHom.mk' (fun θ => χ (x := x₀) (y := x₀) (φ θ))
    fun θ τ => by
      rw [← hχm]
      exact (key x₀ hx₀ (juxtapose (φ θ) (φ τ)) (fun y => T θ y + T τ y) (θ * τ) _ (c θ + c τ)
        (isDomain_juxtapose x₀.2 x₀.2 x₀.2 (hφd θ) (hφd τ))
        (fun p _ => by simp only [Pi.add_apply]; ring) (hmulT _ _ _ _ (hTd θ) (hTd τ))).symm
  refine ⟨δ, fun x hx ψ Q θ f hf he hQ => ?_, fun δ₁ h₁ => MonoidHom.ext fun θ => ?_⟩
  · show HasSignRatio õ õ' ψ (χ (x := x₀) (y := x₀) (φ θ))
    rw [← key x hx ψ Q θ f 0 hf (fun p hp => by rw [add_zero]; exact he p hp) hQ]
    exact hχ x x ψ
  · exact SignedStages.hasSignRatio_tamed_unique (h₁ x₀ hx₀ (φ θ) _ θ (hφc θ)
      (fun p hp => ((hφd θ) p hp _).2 rfl) (isDual_add_const (hTd θ) (c θ))) (hχ x₀ x₀ (φ θ))

/-- **Two systems for tamed paths have one difference** on a non-empty set of joined
generators. -/
theorem existsUnique_hasTamedDifference (hne : P.gens.Nonempty)
    (õ õ' : TamedOrientations P.diagram) : ∃! δ, HasTamedDifference P õ õ' δ := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨δ, hδ, hu⟩ := exists_torsorKey o hk hι hrange hD hjoin õ õ' hx₀
  refine ⟨δ, fun x hx φ T θ _ hT hθ => ?_, hu⟩
  obtain ⟨f, hf⟩ := exists_isDomain φ
  exact hδ x hx φ T θ f hf (fun p hp => ((hf p hp _).1 (hT p hp)).symm) hθ

/-- **Difference one gives isomorphic homology**, at every path. -/
theorem nonempty_levelHomology_equiv_of_difference_one {õ õ' : TamedOrientations P.diagram}
    (h : HasTamedDifference P õ õ' 1) (m : Fin P.diagram.k)
    (J : EndomorphismPath 𝓘(ℝ, Fin P.diagram.d → ℂ)
      (SymmetricProductSpace P.diagram.Surface P.diagram.d)) (L : Set ℤ) :
    Nonempty (levelHomology (tamedCount õ m J P.gens) L ≃ₗ[ℤ[X]]
      levelHomology (tamedCount õ' m J P.gens) L) := by
  classical
  obtain ⟨χ, hχ, hχm, -⟩ := SignedStages.exists_tamedRatioCharacter õ õ'
  -- the character is one at loops
  have hone : ∀ x ∈ P.gens, ∀ ψ : Cls P.diagram.lower P.diagram.upper x x,
      χ (x := x) (y := x) ψ = 1 := by
    intro x hx ψ
    obtain ⟨-, hsurf, -, -⟩ := exists_dualDomains o hk P.diagram.genus_add_k_sub_one hι hrange hD
    obtain ⟨δ, hδ, hu⟩ := exists_torsorKey o hk hι hrange hD hjoin õ õ' hx
    obtain ⟨f, hf⟩ := exists_isDomain ψ
    obtain ⟨T, θ, hT, hθ⟩ := hsurf f (hf.isPeriodicDomain
      (fun i => (P.diagram.isClosed_circles i).1) (fun i => (P.diagram.isClosed_circles i).2)
      (by simp))
    refine SignedStages.hasSignRatio_tamed_unique (hχ x x ψ) ?_
    have := hδ x hx ψ T θ f hf (fun p _ => (hT p).symm) hθ
    rwa [← hu 1 h] at this
  let e : P.diagram.Generator → ℤˣ := fun y =>
    if hy : P.gens.Nonempty ∧ y ∈ P.gens then
      χ (hjoin _ hy.1.some_mem y hy.2).some else 1
  have he : ∀ x ∈ P.gens, ∀ y ∈ P.gens, ∀ φ : Cls P.diagram.lower P.diagram.upper x y,
      χ φ = e x * e y := by
    intro x hx y hy φ
    have hne : P.gens.Nonempty := ⟨x, hx⟩
    simp only [e, dif_pos (show P.gens.Nonempty ∧ x ∈ P.gens from ⟨hne, hx⟩),
      dif_pos (show P.gens.Nonempty ∧ y ∈ P.gens from ⟨hne, hy⟩)]
    set ρ := (hjoin y hy _ hne.some_mem).some
    have h1 := hone _ hne.some_mem (juxtapose (hjoin _ hne.some_mem y hy).some ρ)
    have h2 := hone _ hne.some_mem (juxtapose (juxtapose (hjoin _ hne.some_mem x hx).some φ) ρ)
    rw [hχm] at h1
    rw [hχm, hχm] at h2
    rw [← mul_right_cancel (h2.trans h1.symm), ← mul_assoc, Int.units_mul_self, one_mul]
  refine FlavourLevels.nonempty_linearEquiv_of_units (Equiv.refl P.gens) (fun x => e x.1)
    fun x y n => ?_
  have hc : tamedCount õ' m J P.gens x y n =
      ((e x.1 * e y.1 : ℤˣ) : ℤ) * tamedCount õ m J P.gens x y n := by
    simp only [tamedCount, DiscLevels.weightCount]
    rw [mul_finsum]
    refine finsum_congr fun t => ?_
    rw [← he x.1 x.2 y.1 y.2 t.1.1.1]
    exact FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio (hχ _ _ t.1.1.1) J t.1.2.1
  refine (congrArg (_ * ·) hc).trans ?_
  rw [← mul_assoc, ← Units.val_mul, ← mul_assoc, Int.units_mul_self, one_mul, mul_comm]

end FloerTheory.Differences

end
