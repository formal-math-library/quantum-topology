/-
Two exchanges of handlebodies in a row, read on the surface of a diagram.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.TopTriples
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.DoubleExchange
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ReadExchanges

/-!
# Two exchanges of handlebodies on a diagram

Let a handlebody be exchanged for a second one, and this for a third one, such that each circle of
the second one belongs to the first or to the third one.  Read on the surface of a diagram, their
windings are as for a double exchange.  With one more handle there are two such rows, and for each
of them guarded families of circles in which the product of the two top generators is a top
generator.

## Main results

* `FurtherProofs.FloerNaturality.IsDoubleExchangeSystem.hasDoubleExchangeSpan`: the windings;
* `FurtherProofs.FloerNaturality.IsExchangeSystem.hasTopTriple`: exchanges with one more handle;
* `FurtherProofs.FloerNaturality.HasTopTriple.exists_isGuardedFamily`: guarded families.
-/

open Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FloerAnalysis.BDC FloerAnalysis.Isotopy FloerTheory.AbsoluteGrading
open FloerTheory.TriangleEdges (windingSpan_eq_of_areEquivalentFamilies)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

section Span

variable {F : BasedSurface} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] [CompactSpace S] {w : S} {d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {n : ℕ} {V X Y Z : Body F}
  {x y z : Fin n → SimpleClosedCurve (𝓡 2) F} {a b b' b'' : Fin n → Circle → S}

/-- **Three exchanged handlebodies have good spans**, read on a Riemann surface. -/
theorem IsDoubleExchangeSystem.hasDoubleExchangeSpan (h : IsDoubleExchangeSystem V X Y Z x y z)
    (hd : F.IsReadOn w d) (ha : V.IsReadBy d a) (hb : X.IsReadBy d b) (hb' : Y.IsReadBy d b')
    (hb'' : Z.IsReadBy d b'') (hsa : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hsb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hsb' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' i))
    (hsb'' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b'' i)) :
    HasDoubleExchangeSpan a b b' b'' := by
  choose c hc hcr using fun i => Sutured.Slides.exists_circle_of_curve d (x i)
  choose c' hc' hcr' using fun i => Sutured.Slides.exists_circle_of_curve d (y i)
  choose c'' hc'' hcr'' using fun i => Sutured.Slides.exists_circle_of_curve d (z i)
  have hX : X.IsReadBy d c := ⟨x, h.fst.left, fun i => (hcr i).symm⟩
  have hY : Y.IsReadBy d c' := ⟨y, h.fst.right, fun i => (hcr' i).symm⟩
  have hZ : Z.IsReadBy d c'' := ⟨z, h.snd.right, fun i => (hcr'' i).symm⟩
  have hspan := (h.fst.isDualExchange ha hc hc' hcr hcr').hasDoubleExchangeSpan
    (h.snd.isDualExchange ha hc' hc'' hcr' hcr'') (h.both.isDualExchange ha hc hc'' hcr hcr'')
    (fun i => (h.kept i).imp (fun e => d.injective.image_injective ((hcr i).trans
      (e.trans (hcr' i).symm))) fun e => d.injective.image_injective ((hcr' i).trans
        (e.trans (hcr'' i).symm)))
    (h.fst.left.isOfType.of_homeomorph d.symm.toHomeomorph) (ha.isAttachingFamily hd hsa)
    (hX.isAttachingFamily hd hc) (hY.isAttachingFamily hd hc') (hZ.isAttachingFamily hd hc'')
  have e := windingSpan_eq_of_areEquivalentFamilies (hX.areEquivalentFamilies hb hd hc hsb)
  have e' := windingSpan_eq_of_areEquivalentFamilies (hY.areEquivalentFamilies hb' hd hc' hsb')
  have e'' := windingSpan_eq_of_areEquivalentFamilies (hZ.areEquivalentFamilies hb'' hd hc'' hsb'')
  exact ⟨h.fst.hasExchangeSpan hd ha hb hb' hsa hsb hsb',
    h.snd.hasExchangeSpan hd ha hb' hb'' hsa hsb' hsb'',
    h.both.hasExchangeSpan hd ha hb hb'' hsa hsb hsb'', e ▸ e' ▸ e'' ▸ hspan.middle,
    e ▸ e' ▸ e'' ▸ hspan.ends⟩

end Span

section Triple

variable {F : BasedSurface} {E : PointedDiagram} {m : Fin E.k} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}

/-- **Exchanges with one more handle** have triples with each property that handles make, in both
orders. -/
theorem IsExchangeSystem.hasTriple {Q : ∀ E : PointedDiagram, Fin E.k → Prop}
    {R : ∀ D : MultiDiagram 3, Fin D.k → Fin 3 → Fin 3 → Fin 3 → Prop} (hQ : IsKeptByHandles Q)
    (hR : IsMadeByHandles Q R) {K : Cut F} {n : ℕ} {V X Y : Body K.base}
    {x y : Fin n → SimpleClosedCurve (𝓡 2) K.base} (h : IsExchangeSystem V X Y x y) (e : K.Dual)
    (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d) :
    HasTriple R E m d (K.addDual e X) (K.addDual e Y) (K.addCut Y) ∧
      HasTriple R E m d (K.addDual e X) (K.addCut X) (K.addCut Y) := by
  obtain ⟨P, p, d₀, hP, hd₀, hX, hY, hadm, ht⟩ := h.haveDiagram hQ
  obtain rfl : P.d = n := by
    have := (h.left.isOfType.of_homeomorph d₀.symm.toHomeomorph).genus_unique P.isOfType
    have := P.d_add_one
    omega
  have h' : IsExchangeSystem Y X Y x y := ⟨h.left, h.right, h.disjoint, fun i =>
    (h.exchange i).imp_right fun h2 => ⟨h.right.isOfSystem.2.2.2.2.1 i, h2.2⟩⟩
  exact hR.hasTriple hP hadm ht (h'.hasExchangeSpan hd₀ hY hX hY P.upper_isSmoothEmbedding
    P.lower_isSmoothEmbedding P.upper_isSmoothEmbedding).pure e hd₀ hX hY hk hd

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Exchanges with one more handle** have products of top generators, in both orders. -/
theorem IsExchangeSystem.hasTopTriple {K : Cut F} {n : ℕ} {V X Y : Body K.base}
    {x y : Fin n → SimpleClosedCurve (𝓡 2) K.base} (h : IsExchangeSystem V X Y x y) (e : K.Dual)
    (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d) :
    HasTopTriple E m d (K.addDual e X) (K.addDual e Y) (K.addCut Y) ∧
      HasTopTriple E m d (K.addDual e X) (K.addCut X) (K.addCut Y) :=
  h.hasTriple isKeptByHandles_hasTopClass isMadeByHandles_isTopTriple e hk hd

/-- A product of top generators for three families is one when a fourth family comes first. -/
theorem hasTopImage_cons {c : Fin 3 → CircleFamily E} (hc : AreFamilies E c) {i j l : Fin 3}
    {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {S : MarkedSurface E.Surface}
    {Δ : MultiAnalyticData hc.multi} (h₀ : HasTopImage (markedMultiData S Δ) m hij hjl hil)
    (H₀ : IsProductSetting (markedMulti hc.multi S) m .minus .minus .minus
      (torsionGenerators (markedMulti hc.multi S) m i j)
      (torsionGenerators (markedMulti hc.multi S) m j l)
      (torsionGenerators (markedMulti hc.multi S) m i l)) {b : CircleFamily E}
    (h : AreFamilies E ![b, c i, c j, c l]) (Δ' : MultiAnalyticData h.multi) :
    HasTopImage (markedMultiData S Δ') m (show (1 : Fin 4) ≠ 2 by decide)
      (show (2 : Fin 4) ≠ 3 by decide) (show (1 : Fin 4) ≠ 3 by decide) := by
  have hcov : ∀ a, a = i ∨ a = j ∨ a = l := fun a => by omega
  let e : Fin 3 → Fin 4 := fun a => if a = i then 1 else if a = j then 2 else 3
  have hei : e i = 1 := if_pos rfl
  have hej : e j = 2 := (if_neg hij.symm).trans (if_pos rfl)
  have hel : e l = 3 := (if_neg hil.symm).trans (if_neg hjl.symm)
  have he : Injective e := fun a a' haa => by
    obtain rfl | rfl | rfl := hcov a <;> obtain rfl | rfl | rfl := hcov a' <;>
      simp_all
  have key : ∀ {c' : Fin 3 → CircleFamily E} (h : AreFamilies E c'), c' = c →
      ∃ Δ : MultiAnalyticData h.multi, HasTopImage (markedMultiData S Δ) m hij hjl hil ∧
        IsProductSetting (markedMulti h.multi S) m .minus .minus .minus
          (torsionGenerators (markedMulti h.multi S) m i j)
          (torsionGenerators (markedMulti h.multi S) m j l)
          (torsionGenerators (markedMulti h.multi S) m i l) := by
    rintro _ h rfl
    exact ⟨Δ, h₀, H₀⟩
  obtain ⟨Δ₀, h₁, H₁⟩ := key (h.comp he (by norm_num)) (funext fun a => by
    obtain rfl | rfl | rfl := hcov a <;> simp [hei, hej, hel])
  have h₂ := h₁.of_face (D := markedMulti h.multi S) he (by norm_num) H₁ (markedMultiData S Δ')
  have last : ∀ {x y z : Fin 4} {h₁ : x ≠ y} {h₂ : y ≠ z} {h₃ : x ≠ z}, x = 1 → y = 2 → z = 3 →
      HasTopImage (markedMultiData S Δ') m h₁ h₂ h₃ → HasTopImage (markedMultiData S Δ') m
        (show (1 : Fin 4) ≠ 2 by decide) (show (2 : Fin 4) ≠ 3 by decide)
        (show (1 : Fin 4) ≠ 3 by decide) := by
    rintro _ _ _ _ _ _ rfl rfl rfl h
    exact h
  exact last hei hej hel h₂

variable {ι : Type*} {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ} {β : ι → CircleFamily E}
  {o i j l : ι} {κ : H1 E.Surface} {X Y Z : Body F}

/-- **Guarded families with a product of top generators** for three upper handlebodies. -/
theorem HasTopTriple.exists_isGuardedFamily (ht : HasTopTriple E m d X Y Z) (hk : E.k = 1)
    (hd : F.IsReadOn (E.w m) d) (hχ : ∀ g, χ (realClass g) = 0)
    (hβ : ∀ i, MOV.IsSystem {E.w m} (β i))
    (hS : ∀ a₀ b₀ : CircleFamily E, IsPairedSystem χ m a₀ b₀ (chernTuples m κ)) (hi : i ≠ o)
    (hj : j ≠ o) (hl : l ≠ o) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hspan : HasDoubleExchangeSpan (β o) (β i) (β j) (β l)) (hX : X.IsReadBy d (β i))
    (hY : Y.IsReadBy d (β j)) (hZ : Z.IsReadBy d (β l)) :
    ∃ (a b b' b'' : CircleFamily E) (h : IsGuardedFamily χ m β o ![a, b, b', b''] ![o, i, j, l])
      (S : MarkedSurface E.Surface), ∀ Δ : MultiAnalyticData h.areFamilies.multi,
        HasTopImage (markedMultiData S Δ) m (show (1 : Fin 4) ≠ 2 by decide)
          (show (2 : Fin 4) ≠ 3 by decide) (show (1 : Fin 4) ≠ 3 by decide) := by
  obtain ⟨c, hc, i', j', l', hij', hjl', hil', hadm, hX', hY', hZ', S, _, _, _, Δ', hprod⟩ := ht
  obtain ⟨Δ, rfl⟩ := exists_markedMultiData_eq (M := hc.multi) S Δ'
  let σ : Fin 3 → ι := fun a => if a = i' then i else if a = j' then j else l
  have hσi : σ i' = i := if_pos rfl
  have hσj : σ j' = j := (if_neg hij'.symm).trans (if_pos rfl)
  have hσl : σ l' = l := (if_neg hil'.symm).trans (if_neg hjl'.symm)
  have hcov : ∀ a, a = i' ∨ a = j' ∨ a = l' := fun a => by omega
  have hsm := fun a => (hc.isDiagramFamily a).isSmoothEmbedding
  have hg : IsGuardedFamily χ m β o c σ := by
    refine ⟨hc, fun a => ?_, ?_⟩
    · obtain rfl | rfl | rfl := hcov a
      exacts [hσi ▸ hX.areEquivalentFamilies hX' hd (hβ i).isSmoothEmbedding (hsm _),
        hσj ▸ hY.areEquivalentFamilies hY' hd (hβ j).isSmoothEmbedding (hsm _),
        hσl ▸ hZ.areEquivalentFamilies hZ' hd (hβ l).isSmoothEmbedding (hsm _)]
    · have e : σ ⁻¹' {o} = ∅ := eq_empty_of_forall_notMem fun a ha => by
        obtain rfl | rfl | rfl := hcov a
        exacts [hi (hσi.symm.trans ha), hj (hσj.symm.trans ha), hl (hσl.symm.trans ha)]
      rw [e]
      exact hc.areGuarded hk hadm _
  have H := (hg.isDoubleExchange hk hχ hβ hS hi hj hl hij hjl hil hspan .minus).marked S
  have h₀ := H.hasTopImage hσi hσj hσl hprod
  have H₀ := H.product_turn hσi hσj hσl (markedMultiData S Δ)
  obtain ⟨F₀, hF₀⟩ := exists_cutFamily_of_circles (hβ o).isSmoothEmbedding (hβ o).disjoint
  have := neBot_woundFamilies (hβ o) hF₀
  obtain ⟨b, hb⟩ := (hg.eventually_snoc hk hχ (hβ o) F₀).exists
  have hs := Fin.castSucc_injective 3
  have h : IsGuardedFamily χ m β o ![b, c i', c j', c l'] ![o, i, j, l] := by
    have h := hb.comp (e := ![Fin.last 3, i'.castSucc, j'.castSucc, l'.castSucc])
      (injective_vec₄ i'.castSucc_ne_last.symm (hs.ne hij') j'.castSucc_ne_last.symm
        l'.castSucc_ne_last.symm (hs.ne hil') (hs.ne hjl')) (by norm_num)
    convert h using 1 <;> funext a <;> fin_cases a <;> simp [Fin.snoc, hσi, hσj, hσl]
  exact ⟨b, c i', c j', c l', h, S, hasTopImage_cons hc h₀ H₀ h.areFamilies⟩

end Triple

end FurtherProofs.FloerNaturality
