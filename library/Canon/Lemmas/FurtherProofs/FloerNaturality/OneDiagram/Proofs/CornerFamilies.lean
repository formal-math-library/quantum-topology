/-
Triangle maps at a corner are given by one family.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.TriangleMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.NearbyTriangles

/-!
# Triangle maps of one family

At a corner for a flavour with negative levels the classes of triangles of index zero that are
nowhere negative have bounded multiplicities.  So a triangle map counts the triangles of one regular
family, whatever their multiplicities.

## Main results

* `FurtherProofs.FloerNaturality.IsTriangleCorner.hasBoundedTriangles`: the bound.
* `FurtherProofs.FloerNaturality.IsTriangleMap.exists_isRegularFamily`: the family.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (triangles)
open FloerAnalysis.FlavourLevels (restrictCoeff)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {Δ : MultiAnalyticData D} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {m : Fin D.k} {f : Flavour} {J : Fin N → Fin N → D.PathOn}
  {G₁ : Set (D.Generator i j)} {G₂ : Set (D.Generator j l)} {G₃ : Set (D.Generator i l)}
  {θ : D.Generator j l} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}

/-- A class of triangles that is not negative at the marked points is nowhere negative. -/
theorem multiplicity_nonneg_of_marked (Δ : MultiAnalyticData D) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {ψ : D.TriClass x y v} (h : ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k)
    {q : D.Surface} (hq : q ∉ ⋃ a, familySet D.curve a) {k : ℤ}
    (hk : IsTriangleMultiplicity q ψ k) : 0 ≤ k := by
  obtain ⟨F, hFc, -, hF⟩ := D.exists_triangleDomain_of_class hij hjl hil ψ
  obtain ⟨z, hz, hzq⟩ := Δ.meetsEveryRegion q hq
  have e : F q = F z := isPreconnected_connectedComponentIn.constant
    (hFc.mono (connectedComponentIn_subset _ _)) (mem_connectedComponentIn hq) hzq
  rw [(hF q hq k).1 hk, e]
  exact h z hz _ ((hF z (Δ.marked_finite_and_off.2 z hz) _).2 rfl)

/-- **Bounded classes at a corner** for a flavour with negative levels. -/
theorem IsTriangleCorner.hasBoundedTriangles
    (H : IsTriangleCorner Δ p m f J G₁ G₂ G₃ θ hij hjl hil) (hf : (-1 : ℤ) ∈ f.levels) :
    HasBoundedTriangles Δ G₁ {θ} G₃ := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have : Subsingleton (Fin D.k) := by
    rw [H.one]
    infer_instance
  have hfin := fun x : G₁ => fun v : G₃ => H.finite hf 0 x x.2 v v.2
  set F : G₁ → G₃ → Set ℤ := fun x v => {n | ∃ ψ : D.TriClass x.1 θ v.1,
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
    IsTriangleMultiplicity (D.w m) ψ n ∧
    ∀ q ∉ ⋃ a, familySet D.curve a, ∀ k, IsTriangleMultiplicity q ψ k → 0 ≤ k}
  have : ∀ x v, Finite (F x v) := fun x v => (hfin x v).to_subtype
  choose B hB using fun (x : G₁) (v : G₃) (n : F x v) =>
    FurtherTheory.TriangleLevels.exists_multiplicity_bound_of_antichain Δ hij hjl hil
      (H.triangles x x.2 θ H.mem v v.2) 0 fun _ => (n : ℤ)
  obtain ⟨M, hM⟩ := (finite_range fun q : Σ (x : G₁) (v : G₃), F x v => B q.1 q.2.1 q.2.2).bddAbove
  refine ⟨M, fun x hx y hy v hv ψ hψ h0 z hz k hk => ?_⟩
  obtain rfl : y = θ := hy
  obtain ⟨E, -, -, hE⟩ := D.exists_triangleDomain_of_class hij hjl hil ψ
  have hw : IsTriangleMultiplicity (D.w m) ψ (E (D.w m)) :=
    (hE _ (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) _).2 rfl
  have hn : E (D.w m) ∈ F ⟨x, hx⟩ ⟨v, hv⟩ := ⟨ψ, hψ, hw, fun q hq k hk =>
    multiplicity_nonneg_of_marked Δ hij hjl hil h0 hq hk⟩
  exact (hB ⟨x, hx⟩ ⟨v, hv⟩ ⟨_, hn⟩ ψ hψ (fun m' => Subsingleton.elim m m' ▸ hw) h0 z hz k
    hk).trans (Int.ofNat_le.2 (hM ⟨⟨⟨x, hx⟩, ⟨v, hv⟩, ⟨_, hn⟩⟩, rfl⟩))

/-- **Triangle maps count the triangles of one regular family.** -/
theorem IsTriangleMap.exists_isRegularFamily {P : D.PathOn}
    {φ : (G₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (G₃ × f.levels →₀ ZMod 2)}
    (hφ : IsTriangleMap Δ p m f J G₁ G₂ G₃ θ P φ) (hθ : θ ∈ G₂)
    (hB : HasBoundedTriangles Δ G₁ {θ} G₃) :
    ∃ K, Δ.IsRegularFamily p (withTop J i l P) i j l K ∧
      φ = levelMap (restrictCoeff (fun x v => triangles m K x θ v) G₁ G₃) f.levels := by
  obtain ⟨c, hc, rfl⟩ := hφ
  obtain ⟨B, hB⟩ := hB
  have hzero : ∀ K, Δ.IsRegularFamily p (withTop J i l P) i j l K → ∀ x ∈ G₁, ∀ v ∈ G₃, ∀ n,
      (B : ℤ) < n → triangles m K x θ v n = 0 := by
    rintro K ⟨-, T, -, hK⟩ x hx v hv n hn
    by_contra hne
    obtain ⟨ψ, hψ, hψn, h0⟩ := exists_class_of_triangles_ne_zero hK hne
    exact hn.not_ge (hB x hx θ rfl v hv ψ hψ
      (fun z hz k hk => h0 z (Δ.marked_finite_and_off.2 z hz) k hk) _ (Δ.w_mem m) n hψn)
  obtain ⟨K, hK, hKc⟩ := hc B
  refine ⟨K, hK, congrArg (levelMap · f.levels) (funext₃ fun x v n => ?_)⟩
  rcases le_or_gt n B with hn | hn
  · exact (hKc x x.2 θ hθ v v.2 n hn).symm
  · obtain ⟨K', hK', hKc'⟩ := hc n.toNat
    show c x.1 θ v.1 n = triangles m K x.1 θ v.1 n
    rw [hzero K hK x x.2 v v.2 n hn, ← hKc' x x.2 θ hθ v v.2 n (Int.self_le_toNat n),
      hzero K' hK' x x.2 v v.2 n hn]

end FurtherProofs.FloerNaturality
