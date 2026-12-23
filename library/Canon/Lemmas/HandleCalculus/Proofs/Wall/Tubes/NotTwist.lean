/-
A tube and its twist give different surgeries on a manifold of even form.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyHyperbolic
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SpherePair
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Small

/-!
# The parity obstruction to twisting

A simply connected manifold with even form keeps an even form under a sum with `S² × S²` and gets
an odd one under a sum with the two projective planes.  These are the surgeries on a small circle
with its two tubes; so no tube has the same surgery as its twist.

## Main results

* `HandleCalculus.Wall.HasEvenForm.sphereProductSum`, `HandleCalculus.Wall.HasEvenForm.equiv`:
  evenness is kept.
* `HandleCalculus.Wall.not_twist_of_hasEvenForm`: a tube and its twist differ in their surgeries.
-/

open Set Function Filter Topology Metric Manifold
open BordismB (IsSphereProductSum IsInteriorSum)
open scoped Manifold ContDiff Matrix

noncomputable section

namespace HandleCalculus.Wall

variable {Z W M : ClosedFour} {T : CircleModel → Z.carrier} {F F' : SphereModel → M.carrier}
  {h h' : Z.carrier → M.carrier}

/-- A sum of a simply connected manifold with `S² × S²` is simply connected. -/
theorem simplyConnectedSpace_sphereProductSum [SimplyConnectedSpace Z.carrier]
    (hs : IsSphereProductSum Z W) : SimplyConnectedSpace W.carrier :=
  simplyConnectedSpace_stabilisation (n := 1) ⟨Z, BordismB.Equiv.refl Z, hs⟩

/-- Evenness is kept by isometries. -/
theorem HasEvenForm.congr (hev : HasEvenForm Z) (e : FormsIsometric Z W) : HasEvenForm W := by
  obtain ⟨Q, Q', φ, hQ, hQ', -, hφ⟩ := e
  intro R hR x
  obtain rfl : R = Q' := (existsUnique_form W.orientation).unique hR hQ'
  rw [← φ.apply_symm_apply x, hφ]
  exact hev Q hQ _

/-- Evenness is kept by equivalences. -/
theorem HasEvenForm.equiv [SimplyConnectedSpace Z.carrier] (hev : HasEvenForm Z)
    (e : Z.Equiv W) : HasEvenForm W :=
  hev.congr (.of_equiv e)

/-- Evenness is kept by sums with `S² × S²`. -/
theorem HasEvenForm.sphereProductSum [SimplyConnectedSpace Z.carrier] (hev : HasEvenForm Z)
    (hs : IsSphereProductSum Z W) : HasEvenForm W := by
  obtain ⟨S, ψ, hψ, hs⟩ := hs
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := SimplyConnectedSpace.prod
  have : SimplyConnectedSpace S.carrier := ψ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨P, e, f, hP, hee, hff, hef, hgen⟩ := exists_hyperbolicBasis ψ hψ
  obtain ⟨Q, hQ, -⟩ := existsUnique_form Z.orientation
  intro R hR x
  obtain ⟨Φ, hΦ⟩ := exists_sum_formEquiv hs hQ hP hR (form_injective hQ) (form_injective hP)
  obtain ⟨m, n, hmn⟩ := hgen (Φ x).2
  have hfe : P f e = 1 := by rw [form_symm hP, hef]
  rw [hΦ, hmn]
  refine (hev Q hQ _).add ?_
  simp [hee, hff, hef, hfe]
  exact ⟨m * n, by ring⟩

/-- A sum with a manifold of diagonal form with a positive square is not even. -/
theorem not_hasEvenForm_sum {S : ClosedFour} {p q : ℕ} [SimplyConnectedSpace Z.carrier]
    (hs : IsInteriorSum S Z W) (hd : HasDiagForm S (p + 1) q) : ¬ HasEvenForm W := by
  obtain ⟨P, φ, hP, hφ⟩ := hd
  obtain ⟨Q, hQ, -⟩ := existsUnique_form Z.orientation
  obtain ⟨R, hR, -⟩ := existsUnique_form W.orientation
  obtain ⟨Φ, hΦ⟩ := exists_sum_formEquiv hs hQ hP hR (form_injective hQ)
    (HasDiagForm.injective hφ)
  intro hev
  have h1 := hev R hR (Φ.symm (0, φ.symm (Pi.single 0 1, 0)))
  rw [hΦ, Φ.apply_symm_apply, hφ, φ.apply_symm_apply] at h1
  simp at h1

/-- **If a tube and its twist have one surgery** in a simply connected manifold, the sum with
`S² × S²` is a sum with the planes. -/
theorem exists_planesSum_of_twist [SimplyConnectedSpace Z.carrier] (e₁ : IsExchange Z M T F h)
    (e₂ : IsExchange Z M (linearTube T axialTwist) F' h') (hW : IsSphereProductSum Z W)
    {B : ClosedFour} {Q Q₂ : SphereModel → B.carrier}
    (hQ : IsTwoTubeModel (fun p => (BordismB.gluckTwist p).1) B.orientation Q Q₂) :
    ∃ W', IsInteriorSum B Z W' ∧ W.Equiv W' := by
  obtain ⟨T₀, F₀, h₀, W', F₀', h₀', e, hW', e'⟩ := exists_smallTube hW hQ
  refine ⟨W', hW', ?_⟩
  obtain ⟨Φ, ε, hΦ, hε, hcase⟩ := e.circleTube.exists_isotopy_pair e₁.circleTube
  have hpres := hΦ.preserves 1
  -- the two thinned small tubes see the same manifold
  suffices ∃ r, 0 < r ∧
      (∃ G k, IsExchange Z M (thinCircle r T₀) G k) ∧
        ∃ G k, IsExchange Z M (thinCircle r (linearTube T₀ axialTwist)) G k by
    obtain ⟨r, hr, ⟨G, k, ha⟩, G', k', hb⟩ := this
    exact ((e.thin hr).equiv_target ha).trans (hb.equiv_target (e'.thin hr))
  rcases hcase with heq | heq
  · refine ⟨ε, hε, e₁.exists_of_eq_near (Φ 1) hpres hε heq,
      e₂.exists_of_eq_near (Φ 1) hpres hε fun p hp => ?_⟩
    exact heq (axialTwist p.2 p.1, p.2) ((norm_twistModel p).trans_le hp)
  · obtain ⟨Ψ, δ, hΨ, -, hδ, hend⟩ :=
      e.circleTube.exists_isotopy_twist_twist isOpen_univ (subset_univ _)
    refine ⟨min ε δ, lt_min hε hδ, ?_, ?_⟩
    · refine e₂.exists_of_eq_near ((Φ 1).trans (Ψ 1))
        ((hΦ.trans hΨ).preserves 1) (lt_min hε hδ) fun p hp => ?_
      show Ψ 1 (Φ 1 (T (axialTwist p.2 p.1, p.2))) = T₀ p
      rw [heq (axialTwist p.2 p.1, p.2)
        ((norm_twistModel p).trans_le (hp.trans (min_le_left _ _)))]
      exact hend p (hp.trans (min_le_right _ _))
    · exact e₁.exists_of_eq_near (Φ 1) hpres (lt_min hε hδ) fun p hp =>
        heq p (hp.trans (min_le_left _ _))

/-- **The surgeries on a tube and on its twist differ** for simply connected manifolds of even
form. -/
theorem not_twist_of_hasEvenForm [SimplyConnectedSpace Z.carrier] (hev : HasEvenForm Z)
    (e₁ : IsExchange Z M T F h) (e₂ : IsExchange Z M (linearTube T axialTwist) F' h') :
    False := by
  obtain ⟨x, hx⟩ := exists_isInteriorPoint Z
  obtain ⟨W, hW⟩ := BordismB.exists_isSphereProductSum Z hx
  have := simplyConnectedSpace_sphereProductSum hW
  obtain ⟨B, Q, Q₂, -, hB, hQ⟩ := exists_planesModel
  obtain ⟨W', hW', hE⟩ := exists_planesSum_of_twist e₁ e₂ hW hQ
  exact not_hasEvenForm_sum (p := 0) hW' hB ((hev.sphereProductSum hW).equiv hE)

end HandleCalculus.Wall
