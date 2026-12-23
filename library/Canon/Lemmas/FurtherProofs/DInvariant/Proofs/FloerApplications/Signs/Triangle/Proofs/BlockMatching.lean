import Canon.Lemmas.FloerApplications.Signs.Triangle.Matching
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Triangle.Proofs.MatchingClosed

/-!
# Matching up to further points, for all paths

Let points off three families lie in every block of one of them.  After a change of two given
systems on the classes with unequal multiplicities at the points, one system of the remaining
pair carries with them a system for triangles wherever some base systems do, for all paths at
once.  So the partner of a system can be chosen before the paths also when that family separates.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Signs.exists_system_forall_of_blocks`: the third system, from
  the first two.
* `FurtherProofs.DInvariant.FarFloer.Signs.exists_system_forall_converse_of_blocks`: the first
  system, from the last two.
-/

open scoped Manifold ContDiff

open Set HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.WhitneyPath FloerAnalysis
  FloerAnalysis.Orientation Manifold3 FarFloer.ContactIndependence

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Signs

open _root_.FarFloer.Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] [ConnectedSpace S] {d : ℕ} [T2Space (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)] {a b c : Fin d → Circle → S}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {o₀ab oab : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b))}
  {o₀bc obc : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c))}
  {o₀ac oac : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c))}
  [NeZero d] {ι : Type*} {p : ι → S}
  (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
  (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
  (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
  (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
  (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
  (hp : ∀ i, p i ∈ offTriple (range ∘ a) (range ∘ b) (range ∘ c))

include ha hb hc hab hbc hac has hbs hcs hp

/-- **The third system before the paths**, up to classes that tell the points apart. -/
theorem exists_system_forall_of_blocks
    (hcorner : ∀ ⦃x x' : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
      ⦃y y' : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
      ⦃v v' : ↥(torus (range ∘ a) ∩ torus (range ∘ c))⦄,
      TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
        (x : SymmetricProductSpace S d) y v →
      TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
        (x' : SymmetricProductSpace S d) y' v' →
      Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ c))
        (v : SymmetricProductSpace S d) v') →
      Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
        (x : SymmetricProductSpace S d) x') ∧
      Nonempty (WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
        (y : SymmetricProductSpace S d) y'))
    (h𝒥ab : ∀ J ∈ 𝒥ab, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J)
    (hjoinab : ∀ J₀ ∈ 𝒥ab, ∀ J₁ ∈ 𝒥ab,
      ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
        (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒥ab) ∧ ContinuousOn K (Icc 0 1) ∧ K 0 = J₀ ∧ K 1 = J₁)
    {Ji : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hJi : Ji ∈ 𝒥ab)
    (hi : ∀ (s : ℝ) (q : SymmetricProductSpace S d) (v : Fin d → ℂ),
      Ji s q v = (Complex.I • v : Fin d → ℂ))
    (h𝒥bc : ∀ J ∈ 𝒥bc, IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) J)
    (hjoinbc : ∀ J₀ ∈ 𝒥bc, ∀ J₁ ∈ 𝒥bc,
      ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
        (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒥bc) ∧ ContinuousOn K (Icc 0 1) ∧ K 0 = J₀ ∧ K 1 = J₁)
    {Ji' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hJi' : Ji' ∈ 𝒥bc)
    (hi' : ∀ (s : ℝ) (q : SymmetricProductSpace S d) (v : Fin d → ℂ),
      Ji' s q v = (Complex.I • v : Fin d → ℂ))
    (hcover : ∀ z ∈ (⋃ i, range (b i))ᶜ,
      ∃ i, p i ∈ connectedComponentIn (⋃ i, range (b i))ᶜ z)
    (o₀ac : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c)))
    (oab : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b)))
    (obc : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c))) :
    ∃ (oab' : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b)))
      (obc' : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c)))
      (oac : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c))),
      (∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
          (x : SymmetricProductSpace S d) y) (F : S → ℤ),
        IsDomain (range ∘ a) (range ∘ b) φ F → (∀ i j, F (p i) = F (p j)) →
          HasSignRatio oab oab' φ 1) ∧
      (∀ ⦃x y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
        (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
          (x : SymmetricProductSpace S d) y) (F : S → ℤ),
        IsDomain (range ∘ b) (range ∘ c) φ F → (∀ i j, F (p i) = F (p j)) →
          HasSignRatio obc obc' φ 1) ∧
      ∀ (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
        (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
        (G : Set ↥(torus (range ∘ a) ∩ torus (range ∘ b))),
        TriangleOrientation o₀ab o₀bc o₀ac Jab Jbc Jac 𝒦 G →
          Nonempty (TriangleOrientation oab' obc' oac Jab Jbc Jac 𝒦 G) := by
  obtain ⟨χab, hrab, hmab, hcab⟩ :=
    exists_ratio_character ha hb hab has hbs h𝒥ab hjoinab hJi hi o₀ab oab
  obtain ⟨χbc, hrbc, hmbc, hcbc⟩ :=
    exists_ratio_character hb hc hbc hbs hcs h𝒥bc hjoinbc hJi' hi' o₀bc obc
  obtain ⟨hsab, hsbc, -⟩ := offTriple_subset (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
  obtain ⟨κab, hκm, hκd, hκ1, hκ⟩ := exists_block_factor hmab
    (eq_one_of_parity ha hb hab hmab hcab) (V := (⋃ i, range (b i))ᶜ)
    (fun _ h h' => h (Or.inr h')) (fun i => hsab (hp i)) hcover
  obtain ⟨κbc, hκm', hκd', hκ1', hκ'⟩ := exists_block_factor hmbc
    (eq_one_of_parity hb hc hbc hmbc hcbc) (V := (⋃ i, range (b i))ᶜ)
    (fun _ h h' => h (Or.inl h')) (fun i => hsbc (hp i)) hcover
  obtain ⟨oab', hab'⟩ := exists_orientation_of_character ha hb hab oab hκm hκd
  obtain ⟨obc', hbc'⟩ := exists_orientation_of_character hb hc hbc obc hκm' hκd'
  obtain ⟨oac, ho⟩ := exists_system_forall_of_characters (o₀ab := o₀ab) (o₀bc := o₀bc)
    (o₀ac := o₀ac) (oab := oab')
    (obc := obc') ha hb hc hac hcorner
    (χab := fun x y φ => χab φ * κab φ) (χbc := fun x y φ => χbc φ * κbc φ)
    (fun x y φ J r hJ hr β hβ => by
      rw [hab' φ J r hJ hr β hβ, hrab φ J r hJ hr β hβ, Units.val_mul]
      ring)
    (fun x y φ J r hJ hr β hβ => by
      rw [hbc' φ J r hJ hr β hβ, hrbc φ J r hJ hr β hβ, Units.val_mul]
      ring)
    (fun x y z φ φ' => by rw [hmab, hκm, mul_mul_mul_comm])
    (fun x y z φ φ' => by rw [hmbc, hκm', mul_mul_mul_comm]) hκ hκ'
  exact ⟨oab', obc', oac, fun x y φ F hF h => hκ1 φ F hF h ▸ hab' φ,
    fun x y φ F hF h => hκ1' φ F hF h ▸ hbc' φ, ho⟩

/-- **The first system before the paths**, up to classes that tell the points apart. -/
theorem exists_system_forall_converse_of_blocks
    (hcorner : ∀ ⦃x x' : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
      ⦃y y' : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
      ⦃v v' : ↥(torus (range ∘ a) ∩ torus (range ∘ c))⦄,
      TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
        (x : SymmetricProductSpace S d) y v →
      TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
        (x' : SymmetricProductSpace S d) y' v' →
      Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
        (x : SymmetricProductSpace S d) x') →
      Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ c))
        (v : SymmetricProductSpace S d) v') ∧
      Nonempty (WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
        (y : SymmetricProductSpace S d) y'))
    (h𝒥bc : ∀ J ∈ 𝒥bc, IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) J)
    (hjoinbc : ∀ J₀ ∈ 𝒥bc, ∀ J₁ ∈ 𝒥bc,
      ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
        (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒥bc) ∧ ContinuousOn K (Icc 0 1) ∧ K 0 = J₀ ∧ K 1 = J₁)
    {Ji : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hJi : Ji ∈ 𝒥bc)
    (hi : ∀ (s : ℝ) (q : SymmetricProductSpace S d) (v : Fin d → ℂ),
      Ji s q v = (Complex.I • v : Fin d → ℂ))
    (h𝒥ac : ∀ J ∈ 𝒥ac, IsTamedPath (torus (range ∘ a)) (torus (range ∘ c)) J)
    (hjoinac : ∀ J₀ ∈ 𝒥ac, ∀ J₁ ∈ 𝒥ac,
      ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
        (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒥ac) ∧ ContinuousOn K (Icc 0 1) ∧ K 0 = J₀ ∧ K 1 = J₁)
    {Ji' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hJi' : Ji' ∈ 𝒥ac)
    (hi' : ∀ (s : ℝ) (q : SymmetricProductSpace S d) (v : Fin d → ℂ),
      Ji' s q v = (Complex.I • v : Fin d → ℂ))
    (hcover : ∀ z ∈ (⋃ i, range (c i))ᶜ,
      ∃ i, p i ∈ connectedComponentIn (⋃ i, range (c i))ᶜ z)
    (o₀ab : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b)))
    (oac : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c)))
    (obc : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c))) :
    ∃ (oac' : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c)))
      (obc' : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c)))
      (oab : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b))),
      (∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ c))⦄
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c))
          (x : SymmetricProductSpace S d) y) (F : S → ℤ),
        IsDomain (range ∘ a) (range ∘ c) φ F → (∀ i j, F (p i) = F (p j)) →
          HasSignRatio oac oac' φ 1) ∧
      (∀ ⦃x y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
        (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
          (x : SymmetricProductSpace S d) y) (F : S → ℤ),
        IsDomain (range ∘ b) (range ∘ c) φ F → (∀ i j, F (p i) = F (p j)) →
          HasSignRatio obc obc' φ 1) ∧
      ∀ (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
        (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
        (G : Set ↥(torus (range ∘ a) ∩ torus (range ∘ b))),
        TriangleOrientation o₀ab o₀bc o₀ac Jab Jbc Jac 𝒦 G →
          Nonempty (TriangleOrientation oab obc' oac' Jab Jbc Jac 𝒦 G) := by
  obtain ⟨χbc, hrbc, hmbc, hcbc⟩ :=
    exists_ratio_character hb hc hbc hbs hcs h𝒥bc hjoinbc hJi hi o₀bc obc
  obtain ⟨χac, hrac, hmac, hcac⟩ :=
    exists_ratio_character ha hc hac has hcs h𝒥ac hjoinac hJi' hi' o₀ac oac
  obtain ⟨-, hsbc, hsac⟩ := offTriple_subset (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
  obtain ⟨κac, hκm, hκd, hκ1, hκ⟩ := exists_block_factor hmac
    (eq_one_of_parity ha hc hac hmac hcac) (V := (⋃ i, range (c i))ᶜ)
    (fun _ h h' => h (Or.inr h')) (fun i => hsac (hp i)) hcover
  obtain ⟨κbc, hκm', hκd', hκ1', hκ'⟩ := exists_block_factor hmbc
    (eq_one_of_parity hb hc hbc hmbc hcbc) (V := (⋃ i, range (c i))ᶜ)
    (fun _ h h' => h (Or.inr h')) (fun i => hsbc (hp i)) hcover
  obtain ⟨oac', hac'⟩ := exists_orientation_of_character ha hc hac oac hκm hκd
  obtain ⟨obc', hbc'⟩ := exists_orientation_of_character hb hc hbc obc hκm' hκd'
  obtain ⟨χab, ε, hmab, hdom, h₁, h₂, h₃⟩ := exists_triangle_characters_converse
    (χac := fun v v' φ => χac φ * κac φ) (χbc := fun x y φ => χbc φ * κbc φ)
    (fun u v w φ φ' => by rw [hmac, hκm, mul_mul_mul_comm])
    (fun x y z φ φ' => by rw [hmbc, hκm', mul_mul_mul_comm])
    (fun v y φ φ' F F' k hF hF' h => by
      obtain ⟨p₁, p₂⟩ := hasBlockParity_of_congruent ha hc hb (finite_curves_inter ha hb hab)
        (fun q hq => hF.eventually_eq ha hc hq)
        (fun q hq => hF'.eventually_eq hb hc (offCurves_swap (a := b) (b := c) ▸ hq)) (k := k)
        fun q hq => h q ⟨offTriple_subset.2.2 hq, offCurves_swap (a := b) (b := c) ▸ hq.2⟩
      rw [hκ v φ F hF p₁, hκ' y φ' F' hF' fun P hP hPV z hz u hu => p₂ P hP hPV
        z ⟨hz.1, offCurves_swap (a := b) (b := c) ▸ hz.2⟩
        u ⟨hu.1, offCurves_swap (a := b) (b := c) ▸ hu.2⟩]) hcorner
  obtain ⟨oab, hrab⟩ := exists_orientation_of_character ha hb hab o₀ab hmab hdom
  exact ⟨oac', obc', oab, fun x y φ F hF h => hκ1 φ F hF h ▸ hac' φ,
    fun x y φ F hF h => hκ1' φ F hF h ▸ hbc' φ, fun _ _ _ _ _ o => ⟨twistTriangle o ε hrab
      (fun x y φ J r hJ hr β hβ => by
        rw [hbc' φ J r hJ hr β hβ, hrbc φ J r hJ hr β hβ, Units.val_mul]
        ring)
      (fun x y φ J r hJ hr β hβ => by
        rw [hac' φ J r hJ hr β hβ, hrac φ J r hJ hr β hβ, Units.val_mul]
        ring) h₁ h₂ h₃⟩⟩

end FurtherProofs.DInvariant.FarFloer.Signs

end
