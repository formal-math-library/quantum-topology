/-
Closed nets with other solutions on the left halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MarkedSign
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MixedUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetRelative
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.OneSignPiece

/-!
# One sign in a net

If the solutions on a half with given limits have one sign, then the sign of a closed net does not
change when such a solution is replaced by another one.

## Main result

* `FurtherProofs.PropertyP.MixedPiece.HasOneSign.netSign_eq`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP

namespace MarkedHalf

variable {ϑ Λ E' H' : Type} [Fintype ϑ] {N : Λ → Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {p q : MarkedHalf ϑ N J}

/-- The solution on `q` is near the one on `p` and has the same limit, and the relative sign of the
linearised problems is `1`. -/
private def HasSameSign (p q : MarkedHalf ϑ N J) : Prop :=
  ∃ (_ : IsManifold J ∞ p.slices) (_ : MeasurableSpace p.slices) (_ : BorelSpace p.slices)
    (hp : IsLocalFrameOn J E' ∞ p.frame univ) (S : SliceTerm hp pairTwist) (W : Set p.slices)
    (A : Fin 4 → p.half.toPiece → ℍ[ℝ]) (x : Fin p.half.places.length → p.half.toPiece)
    (D D' : TwistedJets (twistForm pairTwist) imaginaryForms p.half.toPiece.isLocalFrameOn →L[ℝ]
      TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume p.half.toPiece.frame))
    (l l' : TwistedJets (twistForm pairTwist) imaginaryForms p.half.toPiece.isLocalFrameOn →L[ℝ]
      Fin p.half.places.length → ℍ[ℝ] × ℂ),
    p.half.IsRegular S W ∧
    ({ p.half with form := A, point := x } : SolvedHalf ϑ p.frame p.turn p.field).IsRegular S W ∧
    IsNear p.half.toPiece.frame p.half.form A ∧
    IsInsertionLinearization p.half.perturbation p.half.insertions p.half.form p.half.point D l ∧
    IsInsertionLinearization p.half.perturbation p.half.insertions A x D' l' ∧
    relSign (border D l (p.half.insertions.derivPoints pairTwist p.half.form p.half.point))
      (border D' l' (p.half.insertions.derivPoints pairTwist A x)) = 1 ∧
    { p with half := { p.half with form := A, point := x } } = q

private theorem hasSameSign_refl (h : ∃ (_ : IsManifold J ∞ p.slices) (_ : MeasurableSpace p.slices)
    (_ : BorelSpace p.slices) (hp : IsLocalFrameOn J E' ∞ p.frame univ)
    (S : SliceTerm hp pairTwist) (W : Set p.slices), p.half.IsRegular S W) : p.HasSameSign p := by
  obtain ⟨i₁, i₂, i₃, hp, S, W, h⟩ := h
  obtain ⟨⟨D, l⟩, h1, -⟩ := h.isRegularToward.isRegular
  exact ⟨i₁, i₂, i₃, hp, S, W, _, _, D, D, l, l, h, h, .refl _, h1, h1, relSign_self _, rfl⟩

variable {β : Type} [Fintype β] {P P' : β → MarkedHalf ϑ N J} {n : Multiset (MarkedHalf ϑ N J)}
  {U : Ultrafilter ℝ} {s s' : ℤ}

/-- The signs of two closed nets whose left halves carry solutions with the same signs. -/
private theorem HasNetSign.mul_eq_one (h : ∀ b, (P b).HasSameSign (P' b))
    (hn : ∀ q ∈ n, Surjective fun z : Σ x, N (q.label x) => q.copy z.1 z.2)
    (hl : labels n ⊆ labels (Finset.univ.val.map P)) (hU : (U : Filter ℝ) ≤ atTop)
    (hs : HasNetSign U (Finset.univ.val.map P) n s)
    (hs' : HasNetSign U (Finset.univ.val.map P') n s') : s * s' = 1 := by
  choose i₁ i₂ i₃ hP S W A x D D' l l' hS hS' hA hD hD' hr hP' using h
  obtain rfl : P' = _ := funext fun b => (hP' b).symm
  obtain ⟨K, _, _, _, _, _, _, _, F, B, c, L, R, i, hL, hR, ⟨hF, Q, V, hL'⟩, ⟨hF', Q', V', hR'⟩,
    hLR, hs⟩ := hs
  obtain ⟨K₁, _, _, _, _, _, _, _, F₁, B₁, c₁, L₁, R₁, i₁, hL₁, hR₁, ⟨hF₁, Q₁, V₁, hL₁'⟩,
    ⟨hF₁', Q₁', V₁', hR₁'⟩, hLR₁, hs₁⟩ := hs'
  obtain ⟨φ, j, g, hL, hφ⟩ := hL.exists_isSum
  obtain ⟨C, y, h1, h2⟩ := hL.exists_isSum hL' hS'
  let P' : β → MarkedHalf ϑ N J := fun b =>
    { P b with half := { (P b).half with form := A b, point := x b } }
  have h3 : IsNet (Finset.univ.val.map P')
      ({ L with form := C, point := y } : SolvedHalf ϑ F B c) i := ⟨β, _, P', φ, j, g, rfl, h1, hφ⟩
  have h4 (m : Multiset (MarkedHalf ϑ N J)) :
      ∑ _ : Unit, m.map (map (N' := N) fun l => l) = m := by
    rw [Finset.univ_unique, Finset.sum_singleton]
    exact Multiset.map_id' m
  have h5 : labels (Finset.univ.val.map P) = labels (Finset.univ.val.map P') := by
    rw [labels, labels, Multiset.bind_map, Multiset.bind_map]
  have h6 := IsNet.hasSign (γ := Unit) (z := fun _ l => l) (m := fun _ => Finset.univ.val.map P')
    (n := fun _ => n) (i' := fun _ => i₁) (M := fun _ => L₁) (Q := fun _ => R₁)
    (by rw [h4]; exact h3) (by rw [h4]; exact hR) (fun _ => hL₁) (fun _ => hR₁) (fun _ => hn)
    (fun _ => h5 ▸ hl) h2 hR' (fun _ => hL₁') (fun _ => hR₁') hU (fun _ => hLR₁) fun _ => hs₁
  rw [Finset.univ_unique, Finset.prod_singleton] at h6
  obtain ⟨γ, _, q, φ', k, h, rfl, hR, hχ⟩ := hR
  exact (hL.mul_eq_prod_relSign hU h1 hR hR hL' h2 hR' hR' hS hS' hLR h6.1 hs h6.2 hA hD hD').trans
    (Finset.prod_eq_one fun b _ => hr b)

end MarkedHalf

open MarkedHalf

variable {ϑ K Λ E : Type} [Fintype ϑ] {N : Λ → Type} [Fintype E] {κ : E → Λ}
  {p : MixedPiece ϑ (fun e => N (κ e)) K} {k : E → K} {r : ℝ≥0}
  {m n : Multiset (MarkedHalf ϑ N (𝓡 3))} {U : Ultrafilter ℝ} {s s' : ℤ}
  {S : SliceTerm p.isFrame pairTwist} {W : Set p.slices}

/-- **Solutions with one sign** may be exchanged in a closed net. -/
theorem MixedPiece.HasOneSign.netSign_eq (hP : p.HasOneSign k)
    (hp : ∀ v, (p.solved r v).IsRegular S W)
    (hm : ∀ q ∈ m, ∃ (_ : IsManifold (𝓡 3) ∞ q.slices) (_ : MeasurableSpace q.slices)
      (_ : BorelSpace q.slices)
      (hq : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ q.frame univ)
      (S : SliceTerm hq pairTwist) (W : Set q.slices), q.half.IsRegular S W)
    (hn : ∀ q ∈ n, Surjective fun z : Σ x, N (q.label x) => q.copy z.1 z.2) {v v' : p.solutions}
    (hv : p.point v = k) (hv' : p.point v' = k)
    (hl : labels n ⊆ labels (map κ (p.marked r v) ::ₘ m)) (hU : (U : Filter ℝ) ≤ atTop)
    (hs : HasNetSign U (map κ (p.marked r v) ::ₘ m) n s)
    (hs' : HasNetSign U (map κ (p.marked r v') ::ₘ m) n s') : s * s' = 1 := by
  obtain ⟨α, _, q, rfl⟩ : ∃ (α : Type) (_ : Fintype α) (q : α → MarkedHalf ϑ N (𝓡 3)),
      Finset.univ.val.map q = m := ⟨Fin m.toList.length, _, m.toList.get, by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
  have h1 (p : MarkedHalf ϑ N (𝓡 3)) : Finset.univ.val.map (fun a : Option α => a.elim p q) =
      p ::ₘ Finset.univ.val.map q := by
    rw [univ_option]
    exact (Multiset.map_cons _ _ _).trans (congrArg _ (Multiset.map_map _ _ _))
  rw [← h1] at hs hs' hl
  refine HasNetSign.mul_eq_one (fun a => ?_) hn hl hU hs hs'
  cases a with
  | none =>
    obtain ⟨⟨D, l⟩, h5, -⟩ := (hp v).isRegularToward.isRegular
    obtain ⟨⟨D', l'⟩, h6, -⟩ := (hp v').isRegularToward.isRegular
    have h7 : (p.half.later r).solved p.perturbation p.insertions (p.value v') (p.limit v)
        (p.gauge v) = p.solved r v' := by rw [hP.limit_eq hv hv', hP.gauge_eq hv hv']
    have h8 := hp v'
    rw [← h7] at h8
    exact ⟨p.isManifold, p.measurableSpace, p.borelSpace, p.isFrame, S, W, (p.value v').1,
      (p.value v').2, D, D', l, l', hp v, h8, hP.isNear hv hv', h5, h6,
      hP.relSign_eq hv hv' h5 h6, congrArg (fun h => map κ { p.marked r v with half := h }) h7⟩
  | some a => exact hasSameSign_refl (hm _ (Multiset.mem_map_of_mem q (Finset.mem_univ a)))

end FurtherProofs.PropertyP
