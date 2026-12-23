/-
The signs of solutions on nets of halves which have the same limits.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.RelativeSign
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LetterSigns
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SolvedProduct
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SolvedSigns

/-!
# Relative signs on nets

The parts of a net of halves carry solutions, and each of them is replaced by another one near it
with the same limit.  Then the product of the signs of both nets is the product of the relative
signs of the linearised problems on the parts.

## Main results

* `FurtherProofs.PropertyP.relSign_border_sigma`: the relative sign of two families.
* `FurtherProofs.PropertyP.exists_relSign_sigma`: relative signs on a disjoint union.
* `FurtherProofs.PropertyP.SolvedHalf.IsSum.mul_eq_prod_relSign`: the signs of nets.
* `FurtherProofs.PropertyP.NetPiece.mul_eq_prod`: the same if the solutions have given signs.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open Set Manifold MeasureTheory Filter Function

noncomputable section

namespace FurtherProofs.PropertyP

section Family

open ContinuousLinearMap (piMap)

variable {α : Type*} [Fintype α] {E F : α → Type*} [∀ a, NormedAddCommGroup (E a)]
  [∀ a, NormedSpace ℝ (E a)] [∀ a, NormedAddCommGroup (F a)] [∀ a, NormedSpace ℝ (F a)]
  {X Y V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : α → Type*} {ι' : Type*} [∀ a, Fintype (ι a)]
  [Fintype ι'] {T : X ≃L[ℝ] ∀ a, E a} {S : Y ≃L[ℝ] ∀ a, F a} {f : (Σ a, ι a) ≃ ι'}
  {D : Bool → X →L[ℝ] Y} {l : Bool → X →L[ℝ] ι' → V} {m : Bool → (ι' → W) →L[ℝ] ι' → V}
  {D' : Bool → ∀ a, E a →L[ℝ] F a} {l' : Bool → ∀ a, E a →L[ℝ] ι a → V}
  {m' : Bool → ∀ a, (ι a → W) →L[ℝ] ι a → V}

/-- **The relative sign of two families of operators with conditions** is the product of the
relative signs. -/
theorem relSign_border_sigma (hD : ∀ j x a, S (D j x) a = D' j a (T x a))
    (hl : ∀ j x a i, l j x (f ⟨a, i⟩) = l' j a (T x a) i)
    (hm : ∀ j w a i, m j w (f ⟨a, i⟩) = m' j a (fun i => w (f ⟨a, i⟩)) i)
    (h : ∀ j a, (border (D' j a) (l' j a) (m' j a)).IsInvertible)
    (hDD : D true - D false ∈ approximable X Y) :
    relSign (border (D false) (l false) (m false)) (border (D true) (l true) (m true)) =
      ∏ a, relSign (border (D' false a) (l' false a) (m' false a))
        (border (D' true a) (l' true a) (m' true a)) := by
  classical
  have h1 : ∀ a, D' true a - D' false a ∈ approximable (E a) (F a) := fun a => by
    have h2 := comp_mem_approximable (.proj a ∘L S.toContinuousLinearMap)
      (mem_approximable_comp hDD (T.symm.toContinuousLinearMap ∘L .single ℝ E a))
    convert h2 using 1
    ext x
    simp [hD]
  have h3 := fun a => border_sub_mem_approximable (h1 a) (l' false a) (l' true a) (m' false a)
    (m' true a)
  have h4 : piMap (fun a => border (D' true a) (l' true a) (m' true a)) -
      piMap (fun a => border (D' false a) (l' false a) (m' false a)) ∈ approximable _ _ :=
    piMap_mem_approximable h3
  rw [border_eq_sigma (hD false) (hl false) (hm false), border_eq_sigma (hD true) (hl true)
    (hm true), relSign_comp_left ⟨_, rfl⟩, relSign_comp_right (isInvertible_piMap (h false))
    (isInvertible_piMap (h true)) h4 ⟨_, rfl⟩, relSign_piMap (h false) (h true) h3]

end Family

section Sum

open Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {α : Type*} {M : α → Piece G q} {X : Piece G q}
  {j : ∀ a, M a → X} [∀ a, MeasurableSpace (M a)] [∀ a, BorelSpace (M a)] [MeasurableSpace X]
  [BorelSpace X] [Fintype α] {P : Perturbation (I := 𝓡 4) X.frame q}
  {Q : ∀ a, Perturbation (I := 𝓡 4) (M a).frame q} {ι : α → Type*} {ι' κ : Type*}
  [∀ a, Fintype (ι a)] [Fintype ι'] [Fintype κ] {Φ : Type} [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  [FiniteDimensional ℝ Φ] {C' : Insertions X.frame G ι' κ Φ}
  {C : ∀ a, Insertions (M a).frame G (ι a) κ Φ} {f : (Σ a, ι a) ≃ ι'}
  {A : Bool → Fin 4 → X → ℍ[ℝ]} {x : Bool → ∀ a, ι a → M a} {y : Bool → ι' → X}
  {D : Bool → ∀ a, TwistedJets (twistForm q) imaginaryForms (M a).isLocalFrameOn →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (M a).frame)}
  {l : Bool → ∀ a, TwistedJets (twistForm q) imaginaryForms (M a).isLocalFrameOn →L[ℝ]
    ι a → ℍ[ℝ] × Φ}

/-- **Relative signs on a disjoint union**: the linearised problems at two solutions are given by
those on the parts, and their relative sign is the product of the relative signs on the parts. -/
theorem exists_relSign_sigma (hj : ∀ a, IsEmbedding (j a))
    (hb : Bijective fun p : Σ a, M a => j p.1 p.2) (hP : P.IsSum Q j) (hC : C'.IsSum C f j)
    (hC' : C'.IsAdmissible P) (hCa : ∀ a, (C a).IsAdmissible (Q a))
    (hA : ∀ b, IsConnection (𝓡 4) q (A b)) (hx : ∀ b a i, x b a i ∈ (C a).region i)
    (hxy : ∀ b a i, y b (f ⟨a, i⟩) = j a (x b a i))
    (h : ∀ b a, IsInsertionLinearization (Q a) (C a) (fun k z => A b k (j a z)) (x b a) (D b a)
      (l b a))
    (hi : ∀ b a, (border (D b a) (l b a)
      ((C a).derivPoints q (fun k z => A b k (j a z)) (x b a))).IsInvertible) :
    ∃ (D' : Bool → TwistedJets (twistForm q) imaginaryForms X.isLocalFrameOn →L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume X.frame))
      (l' : Bool → TwistedJets (twistForm q) imaginaryForms X.isLocalFrameOn →L[ℝ] ι' → ℍ[ℝ] × Φ),
      (∀ b, IsInsertionLinearization P C' (A b) (y b) (D' b) (l' b)) ∧
      (D' true - D' false ∈ approximable _ _ →
        relSign (border (D' false) (l' false) (C'.derivPoints q (A false) (y false)))
          (border (D' true) (l' true) (C'.derivPoints q (A true) (y true))) =
        ∏ a, relSign (border (D false a) (l false a)
            ((C a).derivPoints q (fun k z => A false k (j a z)) (x false a)))
          (border (D true a) (l true a)
            ((C a).derivPoints q (fun k z => A true k (j a z)) (x true a)))) := by
  obtain ⟨T, hT⟩ := exists_sigma_jets hj hb (twistForm q) imaginaryForms
  obtain ⟨S, hS⟩ := exists_sigma_lp hj hb (twistForm q) imaginaryForms
  choose D' l' h1 hD hl using fun b => exists_isInsertionLinearization_sigma
    (p := fun a => (D b a, l b a)) hj hb hP hC hCa (hx b) (hxy b) hT hS (h b)
  exact ⟨D', l', h1, relSign_border_sigma (T := T) (S := S) (f := f) (D := D') (l := l') (D' := D)
    (l' := l) (m := fun b => C'.derivPoints q (A b) (y b))
    (m' := fun b a => (C a).derivPoints q (fun k z => A b k (j a z)) (x b a)) hD hl
    (fun b => derivPoints_sigma hj hC hC' hCa (hA b) (hx b) (hxy b)) hi⟩

end Sum

namespace SolvedHalf

variable {ϑ N E' H' : Type} [Fintype ϑ] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f f' : Fin 3 → (y : N) → TangentSpace J y}
  {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {α β : Type} [Fintype α] [Fintype β]
  {K : α → Type} [∀ a, TopologicalSpace (K a)] [∀ a, ChartedSpace H' (K a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K a)] {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y}
  {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, K a → ℍ[ℝ]}
  {K' : β → Type} [∀ a, TopologicalSpace (K' a)] [∀ a, ChartedSpace H' (K' a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K' a)] {e' : ∀ a, Fin 3 → (y : K' a) → TangentSpace J y}
  {B' : ∀ a, K' a → Matrix (Fin 4) (Fin 4) ℝ} {b' : ∀ a, K' a → ℍ[ℝ]}
  {L L₁ : SolvedHalf ϑ f A c} {R R₁ : SolvedHalf ϑ f' A' c}
  {M : ∀ a, SolvedHalf ϑ (e a) (B a) (b a)} {Q : ∀ a, SolvedHalf ϑ (e' a) (B' a) (b' a)}
  {φ : ∀ a, K a → N} {φ' : ∀ a, K' a → N}
  {j : ∀ a, (M a).toPiece → L.toPiece} {j₁ : ∀ a, (M a).toPiece → L₁.toPiece}
  {k : ∀ a, (Q a).toPiece → R.toPiece} {k₁ : ∀ a, (Q a).toPiece → R₁.toPiece}
  {g : (Σ a, Fin (M a).places.length) ≃ Fin L.places.length}
  {g₁ : (Σ a, Fin (M a).places.length) ≃ Fin L₁.places.length}
  {h : (Σ a, Fin (Q a).places.length) ≃ Fin R.places.length}
  {h₁ : (Σ a, Fin (Q a).places.length) ≃ Fin R₁.places.length}

omit [Fintype ϑ] in
/-- Two disjoint unions of the same halves are parts of each other. -/
private theorem IsSum.exists_isSum_unit (hL : L.IsSum M φ j g) (hL₁ : L₁.IsSum M φ j₁ g₁) :
    ∃ l k, L.IsSum (fun _ : Unit => L₁) (fun _ => id) l k := by
  refine hL.exists_group (β := Unit) (γ := fun _ => α) (θ := fun _ a => a) (M := fun _ => L₁)
    (ψ := fun _ => id) ⟨fun p p' h => ?_, fun a => ⟨⟨(), a⟩, rfl⟩⟩ (fun _ => hL₁) (fun _ => ?_)
    fun _ _ _ => rfl
  · exact Sigma.ext rfl (heq_of_eq h)
  · exact ⟨(Diffeomorph.refl J N ∞).isLocalDiffeomorph, injective_id, fun _ _ => rfl, fun i y => by
      rw [mfderiv_id]
      rfl⟩

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] {hf : IsLocalFrameOn J E' ∞ f univ}
  {hf' : IsLocalFrameOn J E' ∞ f' univ} {S S₁ : SliceTerm hf pairTwist}
  {S' S₁' : SliceTerm hf' pairTwist} {V V₁ V' V₁' : Set N} {U : Ultrafilter ℝ} {s s₁ : ℤ}

/-- **The sign of a net** is given by its parts. -/
theorem IsSum.hasSign_of_isSum (hU : (U : Filter ℝ) ≤ atTop) (hL : L.IsSum M φ j g)
    (hL₁ : L₁.IsSum M φ j₁ g₁) (hR : R.IsSum Q φ' k h) (hR₁ : R₁.IsSum Q φ' k₁ h₁)
    (hL' : L.IsRegular S V) (hL₁' : L₁.IsRegular S₁ V₁) (hR' : R.IsRegular S' V')
    (hR₁' : R₁.IsRegular S₁' V₁') (hLR : L₁.Glues R₁)
    (hX : ∀ᶠ T in atTop, ∃ X i k, L.toTwistedHalf.IsUnion R.toTwistedHalf X i k T)
    (hs : HasSign U L₁ R₁ s) : L.Glues R ∧ HasSign U L R s := by
  obtain ⟨l, i, hl⟩ := hL.exists_isSum_unit hL₁
  obtain ⟨l', i', hl'⟩ := hR.exists_isSum_unit hR₁
  obtain ⟨t, t', ht, ht', h1⟩ := exists_hasSign (L := fun _ : Unit => L₁) (R := fun _ : Unit => R₁)
    hU (fun _ => hL₁') (fun _ => hR₁') fun _ _ => hLR
  have h2 := hl.hasSign hU hl' hL' hR' (fun _ => hL₁') (fun _ => hR₁') hX (fun _ => hLR)
    (fun _ => hs) fun _ => by
      rw [hs.eq hU hLR (h1 () ())]
      rcases ht () with h3 | h3 <;> rcases ht' () with h4 | h4 <;> simp [h3, h4]
  rwa [Finset.univ_unique, Finset.prod_singleton] at h2

variable [∀ a, IsManifold J ∞ (K a)] [∀ a, MeasurableSpace (K a)] [∀ a, BorelSpace (K a)]
  {he : ∀ a, IsLocalFrameOn J E' ∞ (e a) univ} {P : ∀ a, SliceTerm (he a) pairTwist}
  {W : ∀ a, Set (K a)} {A₁ : ∀ a, Fin 4 → (M a).toPiece → ℍ[ℝ]}
  {x₁ : ∀ a, Fin (M a).places.length → (M a).toPiece}
  {D D₁ : ∀ a, TwistedJets (twistForm pairTwist) imaginaryForms (M a).toPiece.isLocalFrameOn →L[ℝ]
    TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume (M a).toPiece.frame)}
  {l l₁ : ∀ a, TwistedJets (twistForm pairTwist) imaginaryForms
    (M a).toPiece.isLocalFrameOn →L[ℝ] Fin (M a).places.length → ℍ[ℝ] × ℂ}

/-- Other solutions on the parts of a disjoint union are one solution on it. -/
theorem IsSum.exists_isSum (hL : L.IsSum M φ j g) (hL' : L.IsRegular S V)
    (hM : ∀ a, ({ M a with form := A₁ a, point := x₁ a } :
      SolvedHalf ϑ (e a) (B a) (b a)).IsRegular (P a) (W a)) :
    ∃ (B₁ : Fin 4 → L.toPiece → ℍ[ℝ]) (y₁ : Fin L.places.length → L.toPiece),
      ({ L with form := B₁, point := y₁ } : SolvedHalf ϑ f A c).IsSum
        (fun a => { M a with form := A₁ a, point := x₁ a }) φ j g ∧
      ({ L with form := B₁, point := y₁ } : SolvedHalf ϑ f A c).IsRegular S V := by
  have h1 : ({ L with
      form := fun i => Piece.sigmaElim hL.isSum.bijective fun a => A₁ a i
      point := fun n => j _ (x₁ (g.symm n).1 (g.symm n).2) } : SolvedHalf ϑ f A c).IsSum
        (fun a => { M a with form := A₁ a, point := x₁ a }) φ j g :=
    ⟨hL.isSum, hL.perturbation, hL.insertions,
      fun a i y => Piece.sigmaElim_apply hL.isSum.bijective (fun a => A₁ a i) a y, hL.limit_eq,
      fun a n => congrArg (fun p : Σ a, Fin (M a).places.length => j p.1 (x₁ p.1 p.2))
        (g.symm_apply_apply ⟨a, n⟩), hL.gauge_eq⟩
  refine ⟨_, _, h1, hL'.isCountData, h1.isRegularToward hL'.isCountData.isAdmissible
    (fun a => (hM a).isCountData.isAdmissible) (fun a => (hM a).isCountData.runsIn) fun a => ?_,
    hL'.gauge_ne_zero⟩
  have h2 := (hM a).isRegularToward
  rwa [← funext fun i => funext (h1.form_eq a i), ← funext fun i => funext (h1.limit_eq a i)] at h2

/-- **The signs of two nets whose parts carry solutions near each other** with the same limits:
their product is the product of the relative signs of the linearised problems on the parts. -/
theorem IsSum.mul_eq_prod_relSign (hU : (U : Filter ℝ) ≤ atTop) (hL : L.IsSum M φ j g)
    (hL₁ : L₁.IsSum (fun a => ({ M a with form := A₁ a, point := x₁ a } :
      SolvedHalf ϑ (e a) (B a) (b a))) φ j₁ g₁) (hR : R.IsSum Q φ' k h) (hR₁ : R₁.IsSum Q φ' k₁ h₁)
    (hL' : L.IsRegular S V) (hL₁' : L₁.IsRegular S₁ V₁) (hR' : R.IsRegular S' V')
    (hR₁' : R₁.IsRegular S₁' V₁') (hM : ∀ a, (M a).IsRegular (P a) (W a))
    (hM₁ : ∀ a, ({ M a with form := A₁ a, point := x₁ a } :
      SolvedHalf ϑ (e a) (B a) (b a)).IsRegular (P a) (W a))
    (hLR : L.Glues R) (hLR₁ : L₁.Glues R₁) (hs : HasSign U L R s) (hs₁ : HasSign U L₁ R₁ s₁)
    (hn : ∀ a, IsNear (M a).toPiece.frame (M a).form (A₁ a))
    (hl : ∀ a, IsInsertionLinearization (M a).perturbation (M a).insertions (M a).form (M a).point
      (D a) (l a))
    (hl₁ : ∀ a, IsInsertionLinearization (M a).perturbation (M a).insertions (A₁ a) (x₁ a) (D₁ a)
      (l₁ a)) :
    s * s₁ = ∏ a, relSign
      (border (D a) (l a) ((M a).insertions.derivPoints pairTwist (M a).form (M a).point))
      (border (D₁ a) (l₁ a) ((M a).insertions.derivPoints pairTwist (A₁ a) (x₁ a))) := by
  obtain ⟨B₁, y₁, h1, h2⟩ := hL.exists_isSum hL' hM₁
  have hX : ∀ᶠ T in atTop, ∃ X i k, L.toTwistedHalf.IsUnion R.toTwistedHalf X i k T := by
    filter_upwards [hLR.eventually_nonempty, eventually_ge_atTop 1] with T ⟨X⟩ hT
    exact ⟨X.space, X.left, X.right, hT, ⟨_, X.isDataUnion.isLongNeck⟩, X.isDataUnion.apply_neck,
      X.complexField_left, X.complexField_right⟩
  obtain ⟨-, h3⟩ := h1.hasSign_of_isSum hU hL₁ hR hR₁ h2 hL₁' hR' hR₁' hLR₁ hX hs₁
  have e0 : ∀ a, (fun i z => L.form i (j a z)) = (M a).form := fun a =>
    funext fun i => funext (hL.form_eq a i)
  have e1 : ∀ a, (fun i z => B₁ i (j a z)) = A₁ a := fun a =>
    funext fun i => funext (h1.form_eq a i)
  have hn' : IsNear L.toPiece.frame L.form B₁ := by
    have h4 : ∀ a y, toForm (L.form - B₁) (j a y) = toForm ((M a).form - A₁ a) y := fun a y => by
      rw [← e0 a, ← e1 a]
      rfl
    choose C hC using fun a => (hn a).exists_norm_le
    refine ⟨(Piece.memLp_sigma_iff hL.isSum.isEmbedding hL.isSum.bijective).2 fun a => ?_,
      ∑ a, |C a|, fun z => ?_⟩
    · simpa only [h4] using (hn a).memLp_two
    · obtain ⟨a, y, rfl⟩ := Piece.exists_eq_of_sigma hL.isSum.bijective z
      rw [h4]
      exact (hC a y).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun a => |C a|)
        (fun a _ => abs_nonneg (C a)) (Finset.mem_univ a)))
  have hx : ∀ b a i, cond b (x₁ a i) ((M a).point i) ∈ (M a).insertions.region i := fun b a i =>
    (hM a).isCountData.isAdmissible.domain_subset i (by
      cases b
      exacts [(hM a).isRegularToward.mem_domain i, (hM₁ a).isRegularToward.mem_domain i])
  obtain ⟨D', l', h4, h5⟩ := exists_relSign_sigma (M := fun a => (M a).toPiece) (X := L.toPiece)
    (A := fun b => cond b B₁ L.form) (x := fun b a i => cond b (x₁ a i) ((M a).point i))
    (y := fun b => cond b y₁ L.point) (D := fun b a => cond b (D₁ a) (D a))
    (l := fun b a => cond b (l₁ a) (l a)) hL.isSum.isEmbedding hL.isSum.bijective hL.perturbation
    hL.insertions hL'.isCountData.isAdmissible (fun a => (hM a).isCountData.isAdmissible)
    (by rintro (_ | _); exacts [hL'.isRegularToward.isSolution.isConnection,
          h2.isRegularToward.isSolution.isConnection])
    hx (by rintro (_ | _) a i; exacts [hL.point_eq a i, h1.point_eq a i])
    (by rintro (_ | _) a; exacts [(e0 a).symm ▸ hl a, (e1 a).symm ▸ hl₁ a])
    (by rintro (_ | _) a; exacts [(e0 a).symm ▸ (hM a).isInvertible_border (hl a),
          (e1 a).symm ▸ (hM₁ a).isInvertible_border (hl₁ a)])
  refine (hs.mul_eq_relSign hU hL' h2 hR' hLR hn' h3 (h4 false) (h4 true)).trans
    ((h5 (hLR.sub_mem_approximable hL' h2 hR' hn' (h4 false) (h4 true))).trans
      (Finset.prod_congr rfl fun a _ => ?_))
  rw [← e0 a, ← e1 a]
  rfl

end SolvedHalf

section Net

variable {ϑ N K : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ} [Fintype ϑ] {α β : Type}
  [Fintype α] [Fintype β] {E : α → Type} [∀ a, Fintype (E a)] {E' : β → Type}
  {p : ∀ a, NetPiece ϑ N (E a) K} {q : ∀ b, NetPiece ϑ N (E' b) K} {σ : ∀ a, E a → ℤˣ}
  {T : ∀ a, E a → NeckTerm hf K} {W : Set N} {u : α → ℝ} {r r' : ℝ≥0}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [MulAction (Fin 2 → ℤˣ) Z] [IsManifold (𝓡 3) ∞ Z] [MeasurableSpace Z] [BorelSpace Z]
  {F F' : Fin 3 → (y : Z) → TangentSpace (𝓡 3) y} {A A' : Z → Matrix (Fin 4) (Fin 4) ℝ}
  {c : Z → ℍ[ℝ]} {L L₁ : SolvedHalf ϑ F A c} {R R₁ : SolvedHalf ϑ F' A' c}
  {φ : ∀ a, (p a).slices → Z} {φ' : ∀ b, (q b).slices → Z} {v v₁ : ∀ a, (p a).solutions}
  {v' : ∀ b, (q b).solutions} {j : ∀ a, ((p a).solved r (v a)).toPiece → L.toPiece}
  {j₁ : ∀ a, ((p a).solved r (v₁ a)).toPiece → L₁.toPiece}
  {k : ∀ b, ((q b).solved r' (v' b)).toPiece → R.toPiece}
  {k₁ : ∀ b, ((q b).solved r' (v' b)).toPiece → R₁.toPiece}
  {g : (Σ a, Fin (p a).places.length) ≃ Fin L.places.length}
  {g₁ : (Σ a, Fin (p a).places.length) ≃ Fin L₁.places.length}
  {h : (Σ b, Fin (q b).places.length) ≃ Fin R.places.length}
  {h₁ : (Σ b, Fin (q b).places.length) ≃ Fin R₁.places.length}
  {hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ}
  {hF' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F' univ}
  {S S₁ : SliceTerm hF pairTwist} {S' S₁' : SliceTerm hF' pairTwist} {V V₁ V' V₁' : Set Z}
  {U : Ultrafilter ℝ} {s s₁ : ℤ} {ε : ∀ a, (p a).solutions → ℤ}

/-- **The signs of the solutions on nets**: if solutions on letters with given signs are replaced by
others with the same limits, then the sign of the net changes like the product of the signs. -/
theorem NetPiece.mul_eq_prod (hU : (U : Filter ℝ) ≤ atTop)
    (hp : ∀ a, (p a).IsRegular r (σ a) (T a) W (u a))
    (hε : ∀ a, v a = v₁ a ∨ (p a).HasSigns (ε a) ∧ (p a).point (v a) = (p a).point (v₁ a))
    (hε' : ∀ a z, ε a z = 1 ∨ ε a z = -1)
    (hL : L.IsSum (fun a => (p a).solved r (v a)) φ j g)
    (hL₁ : L₁.IsSum (fun a => (p a).solved r (v₁ a)) φ j₁ g₁)
    (hR : R.IsSum (fun b => (q b).solved r' (v' b)) φ' k h)
    (hR₁ : R₁.IsSum (fun b => (q b).solved r' (v' b)) φ' k₁ h₁) (hL' : L.IsRegular S V)
    (hL₁' : L₁.IsRegular S₁ V₁) (hR' : R.IsRegular S' V') (hR₁' : R₁.IsRegular S₁' V₁')
    (hLR : L.Glues R) (hLR₁ : L₁.Glues R₁) (hs : SolvedHalf.HasSign U L R s)
    (hs₁ : SolvedHalf.HasSign U L₁ R₁ s₁) : s * s₁ = ∏ a, ε a (v a) * ε a (v₁ a) := by
  have h0 : ∀ a, (p a).limit (v₁ a) = (p a).limit (v a) ∧ (p a).gauge (v₁ a) = (p a).gauge (v a) ∧
      IsNear (p a).half.toPiece.frame ((p a).value (v a)).1 ((p a).value (v₁ a)).1 := fun a => by
    rcases hε a with h1 | ⟨h1, h2⟩
    · rw [h1]
      exact ⟨rfl, rfl, .refl _⟩
    · exact ⟨(h1.limit_eq h2).symm, (h1.gauge_eq h2).symm, h1.isNear h2⟩
  choose P Y _ _ _ hY using hp
  have h1 := fun a z => (hY a).isRegular z
  have h2 : ∀ a, (((p a).half.later r).solved (p a).perturbation (p a).insertions
      ((p a).value (v₁ a)) ((p a).limit (v a)) ((p a).gauge (v a))).IsRegular (P a)
        (⋃ e, (p a).copy e '' W) := fun a => by
    rw [← (h0 a).1, ← (h0 a).2.1]
    exact h1 a (v₁ a)
  have h3 : ∀ a, ∃ D l D₁ l₁, IsInsertionLinearization (p a).perturbation (p a).insertions
      ((p a).value (v a)).1 ((p a).value (v a)).2 D l ∧
      IsInsertionLinearization (p a).perturbation (p a).insertions ((p a).value (v₁ a)).1
        ((p a).value (v₁ a)).2 D₁ l₁ ∧
      relSign (border D l ((p a).insertions.derivPoints pairTwist ((p a).value (v a)).1
        ((p a).value (v a)).2)) (border D₁ l₁ ((p a).insertions.derivPoints pairTwist
          ((p a).value (v₁ a)).1 ((p a).value (v₁ a)).2)) = ε a (v a) * ε a (v₁ a) := fun a => by
    obtain ⟨⟨D, l⟩, h3, -⟩ := (h1 a (v a)).isRegularToward.isRegular
    rcases hε a with h4 | ⟨h4, h5⟩
    · rw [← h4]
      refine ⟨D, l, D, l, h3, h3, (relSign_self _).trans ?_⟩
      rcases hε' a (v a) with h5 | h5 <;> rw [h5] <;> rfl
    · obtain ⟨⟨D₁, l₁⟩, h6, -⟩ := (h1 a (v₁ a)).isRegularToward.isRegular
      exact ⟨D, l, D₁, l₁, h3, h6, h4.relSign_eq h5 h3 h6⟩
  choose D l D₁ l₁ hl hl₁ hr using h3
  have h4 : L₁.IsSum (fun a => ((p a).half.later r).solved (p a).perturbation (p a).insertions
      ((p a).value (v₁ a)) ((p a).limit (v a)) ((p a).gauge (v a))) φ j₁ g₁ :=
    ⟨hL₁.isSum, hL₁.perturbation, hL₁.insertions, hL₁.form_eq, fun a i y => by
      rw [← (h0 a).1]
      exact hL₁.limit_eq a i y, hL₁.point_eq, fun a y => by
      rw [← (h0 a).2.1]
      exact hL₁.gauge_eq a y⟩
  have h5 := hL.mul_eq_prod_relSign (A₁ := fun a => ((p a).value (v₁ a)).1)
    (x₁ := fun a => ((p a).value (v₁ a)).2) hU h4 hR hR₁ hL' hL₁' hR' hR₁' (fun a => h1 a (v a)) h2
    hLR hLR₁ hs hs₁ (fun a => (h0 a).2.2) hl hl₁
  exact h5.trans (Finset.prod_congr rfl fun a _ => hr a)

end Net

end FurtherProofs.PropertyP
