/-
From a level with good tubes to a stable diffeomorphism.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.Ends
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.SphereLevel

/-!
# Levels with good tubes

Suppose a three-manifold less two points runs out into two sphere tubes and is surgery on a link
in the three-sphere along tubes which extend to good circle tubes off the spheres.  Surgery on
those stabilises both manifolds of the spheres and turns the level into a three-sphere less two
points, so the stabilised manifolds are equivalent.

## Main results

* `HandleCalculus.Wall.isStablyDiffeomorphic_of_goodLevel`: the stable diffeomorphism.
-/

open Set Function Topology Metric Canon
open Manifold.CircleSurgery (circleVector)
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Wall

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The composite of the radial maps of a thrice thinned tube and one more. -/
private def radial (ρ : ℝ) (r : ℝ × ℝ × ℝ) (z : ℂ) : ℂ :=
  squash ρ (squash r.1 (squash r.2.1 (squash r.2.2 z)))

/-- The composite keeps each ray. -/
private theorem exists_radial {ρ : ℝ} {r : ℝ × ℝ × ℝ} (hρ : 0 < ρ)
    (hr : 0 < r.1 ∧ 0 < r.2.1 ∧ 0 < r.2.2) {s : ℝ} (hs : 0 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : ℂ, ‖u‖ = 1 → radial ρ r ((s : ℂ) * u) = (c : ℂ) * u := by
  obtain ⟨a, ha, h1⟩ := exists_squash_mul hr.2.2 hs
  obtain ⟨b, hb, h2⟩ := exists_squash_mul hr.2.1 ha
  obtain ⟨c, hc, h3⟩ := exists_squash_mul hr.1 hb
  obtain ⟨d, hd, h4⟩ := exists_squash_mul hρ hc
  exact ⟨d, hd, fun u hu => by rw [radial, h1 u hu, h2 u hu, h3 u hu, h4 u hu]⟩

variable {Z Z' M : ClosedFour} {T : CircleModel → Z.carrier} {T' : CircleModel → Z'.carrier}
  {F F' : SphereModel → M.carrier} {h : Z.carrier → M.carrier} {h' : Z'.carrier → M.carrier}
  {N : Type} [TopologicalSpace N] [ChartedSpace R3 N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) N} {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → R3}
  {ψ : SphereThree → N} {σ : Fin L.numComponents → ℝ × ℂ → N}
  {U : Fin L.numComponents → CircleModel → M.carrier}

/-- **A level with good tubes**: two sphere tubes at the ends of a three-manifold less two points,
which is surgery along a link by tubes extending to good circle tubes, have stably diffeomorphic
surgeries. -/
theorem isStablyDiffeomorphic_of_goodLevel [SimplyConnectedSpace Z.carrier]
    [SimplyConnectedSpace Z'.carrier] [SimplyConnectedSpace M.carrier]
    (hev : HasEvenForm Z) (hev' : HasEvenForm Z') (e : IsExchange Z M T F h)
    (e' : IsExchange Z' M T' F' h') {i i' : R3 → N}
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i) (hi' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i')
    (ji : Injective i) (ji' : Injective i') (hii : Disjoint (range i) (range i'))
    {θ₀ φ₀ : Circle} {ι : N → M.carrier}
    (hιs : ∀ y, y ≠ i 0 → y ≠ i' 0 → ContMDiffAt (𝓡 3) (𝓡∂ 4) ∞ ι y)
    (hιd : ∀ y, y ≠ i 0 → y ≠ i' 0 → Injective (mfderiv (𝓡 3) (𝓡∂ 4) ι y))
    (hιi : InjOn ι ({i 0, i' 0} : Set N)ᶜ)
    (hι₀ : ∀ a : R3, a ≠ 0 →
      ι (i a) = F (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ₀))
    (hι₁ : ∀ a : R3, a ≠ 0 →
      ι (i' a) = F' (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector φ₀))
    (g : L.IsSurgeryGluing o τ ψ σ) {ρ : ℝ} (hρ : 0 < ρ)
    (hρP : ∀ j t z, ‖z‖ ≤ ρ → σ j (t, z) ∉ ({i 0, i' 0} : Set N))
    (hU : ∀ j, IsCircleTube M (U j))
    (hdis : Pairwise fun j l => Disjoint (range (U j)) (range (U l)))
    (hUF : ∀ j, Disjoint (range (U j)) (range F)) (hUF' : ∀ j, Disjoint (range (U j)) (range F'))
    (hUι : ∀ j (a : R3) (t : ℝ), a 2 = 0 → U j (a, Circle.exp (2 * π * t)) =
      ι (σ j (t, (((squash ρ a) 0 : ℝ) : ℂ) + (((squash ρ a) 1 : ℝ) : ℂ) * Complex.I)))
    (hg : ∀ j, IsGoodOver T h (U j)) (hg' : ∀ j, IsGoodOver T' h' (U j)) :
    Z.IsStablyDiffeomorphic Z' := by
  obtain ⟨Z₁, Z₁', M₁, r, G, K, T₁, T₁', h₁, h₁', hst, hst', hr, hK, e₁, e₁'⟩ :=
    exists_surgeries hev hev' e e' U hU hdis hg hg'
  set X : Set N := ({i 0, i' 0} : Set N)ᶜ
  have hmem : ∀ {y}, y ∈ X → y ≠ i 0 ∧ y ≠ i' 0 := fun {y} hy => by simpa [X] using hy
  have hσX : ∀ j t, σ j (t, 0) ∈ X := fun j t => hρP j t 0 (by simpa using hρ.le)
  obtain ⟨J, hJ, -, hJd, hJi⟩ := hK.exists_sphereLevel g (S := X)
    (fun y hy => hιs y (hmem hy).1 (hmem hy).2) (fun y hy => hιd y (hmem hy).1 (hmem hy).2) hιi
    hσX (φ := fun j => radial ρ (r j)) (fun j => by simp [radial, squash_zero])
    (fun j q => IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_squash_snd (hr j).2.2 q)
        (isLocalDiffeomorphAt_squash_snd (hr j).2.1 _))
      (isLocalDiffeomorphAt_squash_snd (hr j).1 _)) (isLocalDiffeomorphAt_squash_snd hρ _))
    (fun j s hs => exists_radial hρ (hr j) hs) fun j z t => by
      show U j (squash (r j).1 (squash (r j).2.1 (squash (r j).2.2 (planeIncl z))), _) = _
      rw [squash_planeIncl, squash_planeIncl, squash_planeIncl, hUι j _ t (planeIncl_coords _).2,
        squash_planeIncl, (planeIncl_coords _).1]
      rfl
  have : Nonempty SphereThree := ⟨SphereThree.northPole⟩
  have hEx := g.isSurgeryExchange
  set τS : Fin L.numComponents → ℝ × ℂ → SphereThree := fun j p => toSphereThree (τ j p)
  -- the ends miss the cores
  have hout : ∀ {k k' : R3 → N} {S : SphereModel → M.carrier} {c : Circle}, Injective k →
      Disjoint (range k) (range k') → (∀ j, Disjoint (range (U j)) (range S)) →
      ({k 0, k' 0} : Set N) = ({i 0, i' 0} : Set N) →
      (∀ a : R3, a ≠ 0 → ι (k a) = S (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector c)) →
      ∀ a, k a ∉ tubeCores σ := by
    intro k k' S c jk hkk hS heq hk a hm
    obtain ⟨j, t, hjt⟩ := mem_iUnion.1 hm
    change σ j (t, 0) = k a at hjt
    rcases eq_or_ne a 0 with rfl | ha
    · exact hρP j t 0 (by simpa using hρ.le) (heq ▸ Or.inl hjt)
    refine disjoint_left.1 (hS j) ⟨(0, Circle.exp (2 * π * t)), ?_⟩ ⟨_, (hk a ha).symm⟩
    rw [hUι j 0 t (by simp), squash_zero]
    simpa using congrArg ι hjt
  have hn : ∀ a, i a ∉ tubeCores σ := hout ji hii hUF rfl hι₀
  have hn' : ∀ a, i' a ∉ tubeCores σ := hout ji' hii.symm hUF' (Set.pair_comm _ _) hι₁
  let k := invFunOn ψ (tubeCores τS)ᶜ
  have hk : ∀ {y}, y ∉ tubeCores σ → k y ∉ tubeCores τS ∧ ψ (k y) = y := fun hy =>
    hEx.invFunOn_spec hy
  have hne : ∀ x, x ≠ k (i 0) → x ≠ k (i' 0) → x ∉ tubeCores τS → ψ x ∈ X := by
    rintro x h0 h1 hx (h | h)
    · exact h0 (hEx.injOn hx (hk (hn 0)).1 (h.trans (hk (hn 0)).2.symm))
    · exact h1 (hEx.injOn hx (hk (hn' 0)).1 (h.trans (hk (hn' 0)).2.symm))
  refine ⟨L.numComponents, Z₁, Z₁', hst, hst', equiv_of_levelEnds e₁ e₁'
    (i₀ := k ∘ i) (i₁ := k ∘ i') (J := J) (c₀ := θ₀) (c₁ := φ₀)
    (fun a => IsLocalDiffeomorphAt.comp _ _ (hi a) (hEx.isLocalDiffeomorphAt_invFunOn (hn a)))
    (fun a => IsLocalDiffeomorphAt.comp _ _ (hi' a) (hEx.isLocalDiffeomorphAt_invFunOn (hn' a)))
    (fun a b hab => ji ?_) (fun a b hab => ji' ?_) (disjoint_left.2 ?_)
    (fun x h0 h1 => (hJd x (hne x h0 h1)).1) (fun x h0 h1 => (hJd x (hne x h0 h1)).2)
    (hJi.mono fun x hx => hne x (fun he => hx (Or.inl he)) fun he => hx (Or.inr he))
    (fun a ha => ?_) fun a ha => ?_⟩
  · rw [← (hk (hn a)).2, ← (hk (hn b)).2]
    exact congrArg ψ hab
  · rw [← (hk (hn' a)).2, ← (hk (hn' b)).2]
    exact congrArg ψ hab
  · rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    refine disjoint_left.1 hii (mem_range_self a) ⟨b, ?_⟩
    rw [← (hk (hn a)).2, ← (hk (hn' b)).2]
    exact congrArg ψ hb
  · show J (k (i a)) = K (F _)
    rw [hJ _ (hk (hn a)).1, (hk (hn a)).2, hι₀ a ha]
  · show J (k (i' a)) = K (F' _)
    rw [hJ _ (hk (hn' a)).1, (hk (hn' a)).2, hι₁ a ha]

end HandleCalculus.Wall

end
