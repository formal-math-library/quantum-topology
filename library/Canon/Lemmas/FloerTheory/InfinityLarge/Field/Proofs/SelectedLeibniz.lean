/-
Lemmas only: weighted counts of selected triangles obey the Leibniz rule at every multiplicity.
-/
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.SignedLeibniz
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.SelectedClasses

/-!
# The Leibniz rule of selected triangles with signs

In a triple with finitely many discs of index one and finitely many selected triangles, where
splicing the discs keeps the selection, weight the discs and the selected triangles of each
multiplicity at a point.  When the weights of the configurations over each selected class of index
one add up to zero, the weighted counts obey the Leibniz rule.  For the signs of regular paths and a
regular family they do (Ozsváth and Szabó, Theorem 8.12, class by class, with signs).  Only the
selected triangles need be finitely many, so the triple need not be admissible.

## Main definitions

* `FloerTheory.InfinityLarge.selectedWeightCount`: the weighted count of one multiplicity.
* `FloerTheory.InfinityLarge.selectedSignedTriangles`: the signed one.

## Main results

* `FloerTheory.InfinityLarge.convolve_selectedWeightCounts`: the rule.
* `FloerTheory.InfinityLarge.convolve_selectedSignedTriangles_comm`: a chain map against a cycle.
-/

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration
open FarFloer.ContactIndependence (TriangleOrientation)
open FarFloer.Signs
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerTheory.InfinityLarge

section Weights

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β γ : Fin d → Circle → S} {p : S}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {P : ∀ x y v : SymmetricProductSpace S d,
    TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x y v → Prop}
  {R : Type*} [CommRing R]

/-- The sum of the weights of the selected rigid triangles of multiplicity `n` at the point. -/
def selectedWeightCount (P : ∀ x y v : SymmetricProductSpace S d,
      TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x y v → Prop)
    (s : ∀ (x : Gen α β) (y : Gen β γ) (v : Gen α γ),
      MinusTriangle.RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K x.1 y.1 v.1 → R)
    (p : S) (x : Gen α β) (y : Gen β γ) (v : Gen α γ) (n : ℤ) : R :=
  ∑ᶠ u : {u : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K P x.1 y.1 v.1 //
    IsTriangleMultiplicity p u.1.1.1 n}, s x y v u.1.1

variable (hat : MinusTriangle.SelectedEnds (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K P
    fun _ : Fin 1 => p)
  (hoff : ∀ k, p ∉ range (α k) ∧ p ∉ range (β k) ∧ p ∉ range (γ k))
  {a : ∀ x x', Disc α β Jab x x' → R} {b : ∀ y y', Disc β γ Jbc y y' → R}
  {c : ∀ v v', Disc α γ Jac v v' → R}
  {s : ∀ (x : Gen α β) (y : Gen β γ) (v : Gen α γ),
    MinusTriangle.RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K x.1 y.1 v.1 → R}
  {κ : Gen α β → R}

/-- A multiplicity with a weighted count that is not zero has a selected triangle. -/
theorem exists_of_selectedWeightCount_ne_zero {x : Gen α β} {y : Gen β γ} {v : Gen α γ} {n : ℤ}
    (hne : selectedWeightCount P s p x y v n ≠ 0) :
    ∃ u : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K P x.1 y.1 v.1,
      IsTriangleMultiplicity p u.1.1.1 n := by
  by_contra hc
  have : IsEmpty {u : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K P
      x.1 y.1 v.1 // IsTriangleMultiplicity p u.1.1.1 n} := ⟨fun u => hc ⟨u.1, u.2⟩⟩
  exact hne (finsum_of_isEmpty _)

include hat hoff in
/-- **The Leibniz rule of selected weights**, where the weights over each selected class of index
one of the multiplicity add up to zero. -/
theorem convolve_selectedWeightCounts (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hγ : IsCurveFamily γ) (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
    {x : Gen α β} {y : Gen β γ} {v : Gen α γ} (n : ℤ)
    (hsum : ∀ ψ, IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 1 → P x.1 y.1 v.1 ψ →
      IsTriangleMultiplicity p ψ n →
      Finite {t // MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t
        = ψ} →
      ∑ᶠ t : {t // MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t
        = ψ}, configurationSign a b c s κ x y v t.1 = 0) :
    FlavourLevels.convolve (DiscLevels.weightCount (fun _ _ t : _ => t.1.1) a p)
        (fun x' v => selectedWeightCount P s p x' y v) x v n +
      κ x * FlavourLevels.convolve (DiscLevels.weightCount (fun _ _ t : _ => t.1.1) b p)
        (fun y' v => selectedWeightCount P s p x y' v) y v n =
      FlavourLevels.convolve (fun x v' => selectedWeightCount P s p x y v')
        (DiscLevels.weightCount (fun _ _ t : _ => t.1.1) c p) x v n := by
  classical
  have := hat.finite.1
  have := hat.finite.2.1
  have := hat.finite.2.2
  have := Fintype.ofFinite (Gen α β)
  have := Fintype.ofFinite (Gen β γ)
  have := Fintype.ofFinite (Gen α γ)
  have := hat.discs_ab
  have := hat.discs_bc
  have := hat.discs_ac
  have := hat.triangles
  have h₁ : ∀ k, p ∉ (range ∘ α) k := fun k => (hoff k).1
  have h₂ : ∀ k, p ∉ (range ∘ β) k := fun k => (hoff k).2.1
  have h₃ : ∀ k, p ∉ (range ∘ γ) k := fun k => (hoff k).2.2
  -- each kind of configuration of multiplicity `n`
  have e₁ := fun x' : Gen α β => TriangleLevels.finsum_mul_eq_sum_fibres
    (P := fun (t : Disc α β Jab x x') k => IsClassMultiplicity (range ∘ α) (range ∘ β) p t.1.1 k)
    (Q := fun (t : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K P
      x'.1 y.1 v.1) k => IsTriangleMultiplicity p t.1.1.1 k)
    (S := fun t => IsTriangleMultiplicity p (spliceFirst t.1.1.1 t.2.1.1.1) n) (n := n)
    (fun t => CLS.existsUnique_hasClassMultiplicity h₁ h₂ t.1.1)
    (fun t => existsUnique_isTriangleMultiplicity h₁ h₂ h₃ t.1.1.1)
    (fun t k => hat.nonneg_ab x x' t 0 k) (fun t k => hat.nonneg x' y v t 0 k)
    (fun _ _ => inferInstance) (fun _ _ => inferInstance)
    (fun t t' k m hk hm => by
      have := isTriangleMultiplicity_spliceFirst h₁ h₂ h₃ hk hm
      exact ⟨fun h' => (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ _).unique this h',
        fun e => e ▸ this⟩)
    (a x x') (fun u => s x' y v u.1)
  have e₂ := fun y' : Gen β γ => TriangleLevels.finsum_mul_eq_sum_fibres
    (P := fun (t : Disc β γ Jbc y y') k => IsClassMultiplicity (range ∘ β) (range ∘ γ) p t.1.1 k)
    (Q := fun (t : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K P
      x.1 y'.1 v.1) k => IsTriangleMultiplicity p t.1.1.1 k)
    (S := fun t => IsTriangleMultiplicity p (spliceSecond t.1.1.1 t.2.1.1.1) n) (n := n)
    (fun t => CLS.existsUnique_hasClassMultiplicity h₂ h₃ t.1.1)
    (fun t => existsUnique_isTriangleMultiplicity h₁ h₂ h₃ t.1.1.1)
    (fun t k => hat.nonneg_bc y y' t 0 k) (fun t k => hat.nonneg x y' v t 0 k)
    (fun _ _ => inferInstance) (fun _ _ => inferInstance)
    (fun t t' k m hk hm => by
      have := isTriangleMultiplicity_spliceSecond h₁ h₂ h₃ hk hm
      exact ⟨fun h' => (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ _).unique this h',
        fun e => e ▸ this⟩)
    (b y y') (fun u => s x y' v u.1)
  have e₃ := fun v' : Gen α γ => TriangleLevels.finsum_mul_eq_sum_fibres
    (P := fun (t : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K P
      x.1 y.1 v'.1) k => IsTriangleMultiplicity p t.1.1.1 k)
    (Q := fun (t : Disc α γ Jac v' v) k => IsClassMultiplicity (range ∘ α) (range ∘ γ) p t.1.1 k)
    (S := fun t => IsTriangleMultiplicity p (spliceThird t.1.1.1.1 t.2.1.1) n) (n := n)
    (fun t => existsUnique_isTriangleMultiplicity h₁ h₂ h₃ t.1.1.1)
    (fun t => CLS.existsUnique_hasClassMultiplicity h₁ h₃ t.1.1)
    (fun t k => hat.nonneg x y v' t 0 k) (fun t k => hat.nonneg_ac v' v t 0 k)
    (fun _ _ => inferInstance) (fun _ _ => inferInstance)
    (fun t t' k m hk hm => by
      have := isTriangleMultiplicity_spliceThird h₁ h₂ h₃ hk hm
      exact ⟨fun h' => (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ _).unique this h',
        fun e => e ▸ this⟩)
    (fun u => s x y v' u.1) (c v' v)
  let M := fun t : MinusTriangle.SelectedConfigurations (range ∘ α) (range ∘ β) (range ∘ γ)
      Jab Jbc Jac K P x y v => IsTriangleMultiplicity p (MinusTriangle.glue (range ∘ α) (range ∘ β)
        (range ∘ γ) Jab Jbc Jac K x y v (MinusTriangle.forgetSelection t)) n
  let σ := fun t : MinusTriangle.SelectedConfigurations (range ∘ α) (range ∘ β) (range ∘ γ)
      Jab Jbc Jac K P x y v =>
    configurationSign a b c s κ x y v (MinusTriangle.forgetSelection t)
  obtain ⟨f₁, s₁⟩ := TriangleLevels.finsum_subtype_sigma (fun t => M (.inl (.inl t)))
    fun t => σ (.inl (.inl t))
  obtain ⟨f₂, s₂⟩ := TriangleLevels.finsum_subtype_sigma (fun t => M (.inl (.inr t)))
    fun t => σ (.inl (.inr t))
  obtain ⟨f₃, s₃⟩ := TriangleLevels.finsum_subtype_sigma (fun t => M (.inr t)) fun t => σ (.inr t)
  obtain ⟨-, s₁₂⟩ := TriangleLevels.finsum_subtype_sum (fun t => M (.inl t)) fun t => σ (.inl t)
  obtain ⟨-, stot⟩ := TriangleLevels.finsum_subtype_sum M σ
  -- the sum over the selected configurations is sorted by their classes
  have total : ∑ᶠ t : {t // M t}, σ t.1 = 0 := by
    have := Fintype.ofFinite {t // M t}
    let g := fun t : {t // M t} => MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ)
      Jab Jbc Jac K x y v (MinusTriangle.forgetSelection t.1)
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image g)
      (g := g) fun t ht => Finset.mem_image_of_mem _ ht]
    refine Finset.sum_eq_zero fun ψ hψ => ?_
    obtain ⟨⟨t₀, ht₀⟩, -, rfl⟩ := Finset.mem_image.1 hψ
    have hP := MinusTriangle.selected_glue hat t₀
    have hidx : IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) (g ⟨t₀, ht₀⟩) 1 := by
      rcases t₀ with ((t | t) | t)
      · exact Polygon.isTriangleIndex_spliceFirst hα hβ hγ hαβ hβγ hαγ t.2.1.1.2 t.2.2.1.1.2
      · exact Polygon.isTriangleIndex_spliceSecond hα hβ hγ hαβ hβγ hαγ t.2.1.1.2 t.2.2.1.1.2
      · exact Polygon.isTriangleIndex_spliceThird hα hβ hγ hαβ hβγ hαγ t.2.1.1.1.2 t.2.2.1.2
    -- over a selected class every configuration is selected
    let F : {t : {t // M t} // g t = g ⟨t₀, ht₀⟩} → {t // MinusTriangle.glue (range ∘ α)
        (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t = g ⟨t₀, ht₀⟩} :=
      fun t => ⟨MinusTriangle.forgetSelection t.1.1, t.2⟩
    have hF : Function.Bijective F := by
      refine ⟨fun t t' e => Subtype.ext (Subtype.ext ?_), ?_⟩
      · refine (Sum.map_injective.2 ⟨Sum.map_injective.2 ⟨?_, ?_⟩, ?_⟩)
          (congrArg Subtype.val e :)
        · exact Function.injective_id.sigma_map fun _ =>
            Function.injective_id.prodMap Subtype.val_injective
        · exact Function.injective_id.sigma_map fun _ =>
            Function.injective_id.prodMap Subtype.val_injective
        · exact Function.injective_id.sigma_map fun _ =>
            Subtype.val_injective.prodMap Function.injective_id
      · rintro ⟨t, ht⟩
        have hP' : P x.1 y.1 v.1 (MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ)
            Jab Jbc Jac K x y v t) := by rw [ht]; exact hP
        have hM := ht₀
        change IsTriangleMultiplicity p (g ⟨t₀, ht₀⟩) n at hM
        rw [← ht] at hM
        obtain ⟨t', rfl⟩ : ∃ t' : MinusTriangle.SelectedConfigurations (range ∘ α) (range ∘ β)
            (range ∘ γ) Jab Jbc Jac K P x y v, MinusTriangle.forgetSelection t' = t := by
          rcases t with (⟨x', o, u⟩ | ⟨y', o, u⟩) | ⟨v', u, o⟩
          · exact ⟨.inl (.inl ⟨x', o, u, (hat.first x x' y v o u.1.1).1 hP'⟩), rfl⟩
          · exact ⟨.inl (.inr ⟨y', o, u, (hat.second x y y' v o u.1.1).1 hP'⟩), rfl⟩
          · exact ⟨.inr ⟨v', ⟨u, (hat.third x y v' v o u.1.1).1 hP'⟩, o⟩, rfl⟩
        exact ⟨⟨⟨t', hM⟩, ht⟩, rfl⟩
    rw [← hsum _ hidx hP ht₀ (Finite.of_surjective F hF.2),
      ← finsum_eq_of_bijective F hF (f := fun t => σ t.1.1) (fun _ => rfl),
      finsum_eq_sum_of_fintype]
    exact Finset.sum_subtype (p := fun t => g t = g ⟨t₀, ht₀⟩) _
      (fun t => by rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ t)) _
  rw [stot, s₁₂, s₁, s₂, s₃] at total
  have g₁ : ∀ x', (∑ᶠ f : {f : Disc α β Jab x x' × MinusTriangle.SelectedTriangles (range ∘ α)
      (range ∘ β) (range ∘ γ) K P x'.1 y.1 v.1 // M (.inl (.inl ⟨x', f⟩))},
      σ (.inl (.inl ⟨x', f.1⟩))) = ∑ k ∈ Finset.Icc 0 n,
        DiscLevels.weightCount (fun _ _ t : _ => t.1.1) a p x x' k *
          selectedWeightCount P s p x' y v (n - k) :=
    fun x' => (e₁ x').2
  have g₂ : ∀ y', (∑ᶠ f : {f : Disc β γ Jbc y y' × MinusTriangle.SelectedTriangles (range ∘ α)
      (range ∘ β) (range ∘ γ) K P x.1 y'.1 v.1 // M (.inl (.inr ⟨y', f⟩))},
      σ (.inl (.inr ⟨y', f.1⟩))) = κ x * ∑ k ∈ Finset.Icc 0 n,
        DiscLevels.weightCount (fun _ _ t : _ => t.1.1) b p y y' k *
          selectedWeightCount P s p x y' v (n - k) := fun y' => by
    refine Eq.trans ?_ (congrArg (κ x * ·) (e₂ y').2)
    exact (mul_finsum' _ _ (Set.toFinite _)).symm
  have g₃ : ∀ v', (∑ᶠ f : {f : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ β) (range ∘ γ)
      K P x.1 y.1 v'.1 × Disc α γ Jac v' v // M (.inr ⟨v', f⟩)},
      σ (.inr ⟨v', f.1⟩)) = -∑ k ∈ Finset.Icc 0 n, selectedWeightCount P s p x y v' k *
        DiscLevels.weightCount (fun _ _ t : _ => t.1.1) c p v' v (n - k) := fun v' => by
    refine Eq.trans ?_ (congrArg Neg.neg (e₃ v').2)
    exact finsum_neg_distrib _
  simp only [g₁, g₂, g₃, Finset.sum_neg_distrib, ← Finset.mul_sum] at total
  simp only [FlavourLevels.convolve, finsum_eq_sum_of_fintype]
  linear_combination total

end Weights

section Counts

variable {n : ℕ} {D : MultiDiagram n} {i j l : Fin n}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set (D.Generator i j)}

/-- The signed count of the selected rigid triangles of multiplicity `k` at `q`. -/
def selectedSignedTriangles (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    (P : ∀ x y v : SymmetricProductSpace D.Surface D.d, TriangleClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y v → Prop)
    (K : D.FamilyOn) (q : D.Surface) (x : D.Generator i j)
    (y : D.Generator j l) (v : D.Generator i l) (k : ℤ) : ℤ :=
  selectedWeightCount (R := ℤ) (α := D.curve i) (β := D.curve j) (γ := D.curve l) (K := K) P
    (fun x y v A => o.triangleSign (x := x) (y := y) (v := v) K A.1.1 A.2.1) q x y v k

end Counts

section Signs

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K) (hk : D.k = 1) (m : Fin D.k)
  {oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
    (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set (D.Generator i j)} (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G)
  (hK𝒦 : K ∈ 𝒦)
  (P : ∀ x y v : SymmetricProductSpace D.Surface D.d, TriangleClass (torus (range ∘ D.curve i))
    (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y v → Prop)

include hij hjl hil hp hp' hJij hJjl hJil hK hk hK𝒦 in
/-- **Against a cycle the signed selected triangles are a chain map in every multiplicity.** -/
theorem convolve_selectedSignedTriangles_comm
    (hat : MinusTriangle.SelectedEnds (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (J i j) (J j l) (J i l) K P fun _ : Fin 1 => D.w m)
    {θ : D.Generator j l}
    (hθ : ∀ (y : D.Generator j l) k, TriangleLevels.signedDiscs obc (J j l) (D.w m) θ y k = 0)
    (x : D.Generator i j) (v : D.Generator i l) (n : ℤ) :
    FlavourLevels.convolve (TriangleLevels.signedDiscs oab (J i j) (D.w m))
        (fun x' v => selectedSignedTriangles o P K (D.w m) x' θ v) x v n =
      FlavourLevels.convolve (fun x v' => selectedSignedTriangles o P K (D.w m) x θ v')
        (TriangleLevels.signedDiscs oac (J i l) (D.w m)) x v n := by
  classical
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨g⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨q, e, he⟩ := Δ.exists_isStripTarget
  have hcharts := Δ.hasBoundedCharts_of_isRegularFamily m hij hjl hil hp hp' hJij
    hJjl hJil hindex hK g he le_rfl
  obtain ⟨-, T, -, hfam⟩ := id hK
  have h := convolve_selectedWeightCounts (R := ℤ) (p := D.w m) hat
    (a := fun x y (t : Disc (D.curve i) (D.curve j) (J i j) x y) =>
      oab.diskSign (x := x) (y := y) (J i j) t.1.1 t.2.1)
    (b := fun x y (t : Disc (D.curve j) (D.curve l) (J j l) x y) =>
      obc.diskSign (x := x) (y := y) (J j l) t.1.1 t.2.1)
    (c := fun x y (t : Disc (D.curve i) (D.curve l) (J i l) x y) =>
      oac.diskSign (x := x) (y := y) (J i l) t.1.1 t.2.1)
    (s := fun x y v A => o.triangleSign (x := x) (y := y) (v := v) K A.1.1 A.2.1)
    (fun k => ⟨D.w_notMem_circle' m i k, D.w_notMem_circle' m j k, D.w_notMem_circle' m l k⟩)
    (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
    (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil)
    (κ := fun x => (-1) ^ (o.degree x).val) (x := x) (y := θ) (v := v) n fun ψ hψ _ hn _ => by
      obtain ⟨C, hC⟩ :=
        Δ.exists_energy_bound_class hij hjl hil hJij.path hJjl.path hJil.path hfam g ψ
      have hb : ∀ m' r, IsTriangleMultiplicity (D.w m') ψ r → r ≤ (n.toNat : ℤ) := fun m' r hr => by
        obtain rfl := Subsingleton.elim m' m
        exact ((existsUnique_isTriangleMultiplicity (D.w_notMem_circle' _ i)
          (D.w_notMem_circle' _ j) (D.w_notMem_circle' _ l) ψ).unique hr hn).trans_le
          (Int.self_le_toNat n)
      exact TriangleLevels.finsum_signOf_eq_zero Δ hij hjl hil hp hp' hJij
        hJjl hJil hK he o hK𝒦 hψ fun u hu =>
          hcharts x θ v (fun _ => ψ) u n.toNat C hu (fun _ => ⟨1, le_rfl, hψ⟩) (fun _ => hb)
            fun a => hC (u a) (hu a)
  simp only [TriangleLevels.signedDiscs] at hθ ⊢
  simp only [FlavourLevels.convolve, selectedSignedTriangles, hθ, zero_mul, Finset.sum_const_zero,
    finsum_zero, mul_zero, add_zero] at h ⊢
  exact h

end Signs

end FloerTheory.InfinityLarge

end
