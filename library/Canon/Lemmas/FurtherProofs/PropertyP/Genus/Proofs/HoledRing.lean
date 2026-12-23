/-
The numbers of solutions on rings of two holed tubes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.RingNumber
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.RingRest
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.RingSigns

/-!
# Rings of two holed tubes

Two copies of a holed tube over a surface of genus two are joined to a ring by two tubes.  On the
holed tube there is exactly one solution for each critical point.  All solutions on the ring without
the two tubes have the same sign, since all rings of two plain tubes have the same sign.  Therefore
the number of solutions on the ring for eight copies of the surface in one of the tubes is not zero.

## Main result

* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder.exists_holedRing`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate NNReal
open Set Function Manifold Filter
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {ϑ N : Type} [Fintype ϑ] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N]
  [CompactSpace N] [T2Space N] [Nonempty N] [MeasurableSpace N] [BorelSpace N]
  {o₁ : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o₁} {A : N → Matrix (Fin 4) (Fin 4) ℝ}
  {c : N → ℍ[ℝ]} {M : SurfaceNeck} {Φ : ℝ × N → M.piece}
  {p : ℤˣ × ℤˣ → NetPiece ϑ N ℤˣ (Fin 3 → ℤˣ)} {t : ℤˣ → NetPiece ϑ N ℤˣ (Fin 3 → ℤˣ)}
  {q : NetPiece ϑ N ℤˣ (Fin 3 → ℤˣ)} {T : ℤˣ → NeckTerm f.isFrame (Fin 3 → ℤˣ)} {V : Set N}
  {r r' : ℝ≥0} {δ : ℝ} {σ : ∀ k, (p k).solutions → ℤ} {ht : IsTwist f.toFun pairTwist}
  {U : Ultrafilter ℝ}

/-- **The ring of two holed tubes** `q` with eight copies of the surface in one of the two tubes
between them. -/
theorem SurfaceNeck.IsCylinder.exists_holedRing (hM : M.IsCylinder Φ f.toFun)
    (hA : ∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A y i k)
    (hA' : ∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ (g : Fin 2 → ℤˣ) y, A (g • y) = A y) (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c)
    (hc' : ∀ y, c y * c y = -1) (hcg : ∀ (g : Fin 2 → ℤˣ) y, c (g • y) = c y) {u : M.piece → ℍ[ℝ]}
    (hu : ∀ ⦃R : Piece (Fin 2 → ℤˣ) pairTwist⦄ ⦃τ : R → ℝ⦄
      ⦃k : OpenPartialHomeomorph (ℝ × N) R⦄, IsProductPart (Fin 2 → ℤˣ) f.toFun R.frame univ τ A k →
        Piece.IsPart (fun x => Φ (k.symm x)) ∧
          Piece.CarriesField (fun x => Φ (k.symm x)) (fun x => c (k.symm x).2) u)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (G : ℤˣ → ℝ) (hT : ∀ b, (T b).term.IsLoopSum ht V) (hU : (U : Filter ℝ) ≤ atTop)
    -- the holed tube
    (hq : q.HasEnds f.toFun (fun s => -s) (fun _ => A) fun _ => c)
    (hqc : q.half.toPiece.IsConnected) (hq0 : 0 < q.half.card) (hql : q.places = [])
    (hqr : q.IsRegular r (fun s => -s) (fun _ => T 1) V (∑ s, G (-s) - q.half.degree δ))
    (z : (Fin 3 → ℤˣ) → q.solutions) (hz : ∀ k, q.point (z k) = fun _ => k)
    (hz' : ∀ v, HasTrivialEnds q.half.toPiece.frame pairTwist q.half.time (q.value v).1 ↔
      v ∈ range z)
    -- the plain tubes
    (hq' : ∀ b, (t b).IsTube f.toFun A c [])
    (htr : ∀ b, (t b).IsRegular r (fun s => -s) (fun _ => T b) V
      (∑ s, G (-s) - (t b).half.degree δ))
    (htr' : ∀ b, (t b).IsRegular r' (fun s => -s) (fun _ => T b) V
      (-∑ s, G s - (t b).half.degree (-δ)))
    (τ : ∀ b, (Fin 3 → ℤˣ) ≃ (t b).solutions) (hτ : ∀ b x, (t b).point (τ b x) = fun _ => x)
    (hR : ∃ (b : Bool → ℤˣ) (x : Bool → Fin 3 → ℤˣ) (s : ℤˣ), (∀ i, x i 1 = x i 0) ∧
      x true 0 = -x false 0 ∧ ∀ i, HasNetSign U
        (Finset.univ.val.map fun a : Bool => ((t (b i)).labelled r (τ (b i) (x i))).map
          fun s => ringJoint ⟨a, s⟩)
        (Finset.univ.val.map fun a : Bool => ((t (b i)).labelled r' (τ (b i) (x i))).map
          (Prod.mk a)) s)
    -- the letters
    (hp : ∀ k, (p k).IsTube f.toFun A c [fun z => conj (M.plane (Φ z)) + 1])
    (hpr : ∀ k, (p k).IsRegular r (fun s => -s) (fun s => T (letterColour k s)) V
      (∑ s, G (-s) - (p k).half.degree δ))
    (hpp : ∀ k v, (p k).point v 1 1 = (p k).point v 1 0 ∧
      (p k).point v (-1) = nextSigns k.1 k.2 ((p k).point v 1))
    (hσ : ∀ s, (p (s, -s)).HasSigns (σ (s, -s)))
    (hσ' : ∀ s x, x 1 = x 0 → ∑ v with (p (s, -s)).point v 1 = x, σ (s, -s) v ≠ 0) :
    ∃ (X : TwistedSpace) (k : M.piece → X.toPiece) (hk : Piece.IsPart k), X.IsConnected ∧
      (M.cut hk).IsConnected ∧ Piece.CarriesField k u X.complexField ∧
        number X (M.places hk 8) ≠ 0 := by
  classical
  -- the three rings
  let b : Option ℤˣ → Bool → NetPiece ϑ N ℤˣ (Fin 3 → ℤˣ) := fun y =>
    y.elim (fun _ => q) fun d a => cond a q (t d)
  let e : Option ℤˣ → Bool → ℤˣ := fun y => y.elim (fun _ => 1) fun d a => cond a 1 d
  have hb : ∀ y a, (b y a).HasEnds f.toFun (fun s => -s) (fun _ => A) fun _ => c := by
    rintro (_ | d) (_ | _)
    exacts [hq, hq, (hq' d).hasEnds, hq]
  have hbc : ∀ y a, (b y a).half.toPiece.IsConnected := by
    rintro (_ | d) (_ | _)
    exacts [hqc, hqc, (hq' d).exists_isTube.elim fun τ ⟨w, h, _⟩ => hM.isConnected_of_isTube h, hqc]
  have hbl : ∀ y a, (b y a).places = [] := by
    rintro (_ | d) (_ | _)
    exacts [hql, hql, (hq' d).exists_isTube.elim fun τ ⟨w, _, h⟩ => List.forall₂_nil_left_iff.1 h,
      hql]
  have hbr : ∀ y a, (b y a).IsRegular r (fun s => -s) (fun _ => T (e y a)) V
      (∑ s, G (-s) - (b y a).half.degree δ) := by
    rintro (_ | d) (_ | _)
    exacts [hqr, hqr, htr d, hqr]
  have hbt : ∀ y, ∃ a, 0 < (b y a).half.card := by
    rintro (_ | d)
    exacts [⟨true, hq0⟩, ⟨true, hq0⟩]
  choose X k o g ε ν φ j hX ho hol hor hφ hν using fun y => hM.exists_ringRest
    (T := fun a => T (e y a)) hA hA' hAg hc hc' hcg hu (hb y) (hbc y) (hbt y) (hbl y) hδ G (hbr y)
  obtain ⟨δ', ζ, hs, hn⟩ := hM.exists_ringSigns (E := fun _ => Bool × ℤˣ)
    (η := fun _ => Equiv.refl _) (d := fun y k => e y (ringJoint.symm k).1) ho hp hq' hδ G hT hor
    hpr htr' τ hτ hU hpp hσ hσ'
  -- words of letters at which the sign of the term changes
  let P := SolvedChain.point p letterColour
  have hC : ∀ c, (P c 1).2 1 = (P c 1).2 0 ∧
      (P c (-1)).2 = nextSigns (P c 1).1 (P c (-1)).1 (P c 1).2 := fun c => hpp c.1 c.2
  have hCT : ∀ σ x, x 1 = x 0 → ∃ c, P c 1 = (σ, x) ∧ (P c (-1)).1 = -σ := fun s x hx => by
    obtain ⟨v, hv, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hσ' s x hx)
    exact ⟨⟨(s, -s), v⟩, Prod.ext rfl (Finset.mem_filter.1 hv).2, rfl⟩
  have h1 : ∀ y (v : ∀ a, (b y a).solutions) (x : Bool → Fin 3 → ℤˣ),
      (∀ i, (b y i).point (v i) = fun _ => x i) → ∀ i s,
      (e y (ringJoint.symm (ringJoint ⟨i, s⟩)).1, (o y).point (ν y v) (ringJoint ⟨i, s⟩)) =
        (e y i, x i) := fun y v x hx i s => by
    rw [Equiv.symm_apply_apply, (hν y v).1, hx]
  have h2 : ∀ a : Bool, ringJoint ⟨a, -1⟩ = (a, 1) ∧ ringJoint ⟨!a, 1⟩ = (a, -1) := by decide
  have h3 : ∀ y (v : ∀ a, (b y a).solutions) (x : Bool → Fin 3 → ℤˣ),
      (∀ i, (b y i).point (v i) = fun _ => x i) → ∀ w : Bool → List (Σ k, (p k).solutions),
      (∀ i, Leads P (e y i, x i) (w i) (e y (!i), x (!i))) →
      (∀ i, ∀ c ∈ w i, (P c 1).1 ≠ (P c (-1)).1) → _ := fun y v x hx w hw hw' =>
    hs y (ν y v) w (fun a => by
      have h4 := h1 y v x hx a (-1)
      have h5 := h1 y v x hx (!a) 1
      rw [(h2 a).1] at h4
      rw [(h2 a).2] at h5
      exact h4 ▸ h5 ▸ hw a) fun a =>
        (List.countP_eq_zero.2 fun c hc h => hw' a c hc (of_decide_eq_true h)).trans_ne zero_ne_one
  have h4 : ∀ y v, (((o y).labelled r (ν y v)).map (Equiv.refl _)).IsPair fun i =>
      (b y i).labelled r (v i) := fun y v =>
    ⟨φ y, j y, _, (hν y v).2.2.choose_spec, fun i s => ⟨ringJoint ⟨i, s⟩, rfl, hφ y i s⟩⟩
  -- all rings have the same sign
  obtain ⟨d, x', s, hx', hxx, hR⟩ := hR
  have key : ∀ x : Fin 3 → ℤˣ, x 1 = x 0 → ζ none (ν none fun _ => z x) = s := fun x hx => by
    obtain ⟨i, hi⟩ : ∃ i, x' i 0 = x 0 := by
      rcases eq_or_ne (x' false 0) (x 0) with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, by rw [hxx, Int.units_ne_iff_eq_neg.1 h, neg_neg]⟩
    obtain ⟨w₁, hw₁, hw₁'⟩ := exists_turned_walk hC hCT (P := (1, x)) (Q := (d i, x' i)) hx
      (hx' i) hi.symm
    obtain ⟨w₂, hw₂, hw₂'⟩ := exists_turned_walk hC hCT (P := (d i, x' i)) (Q := (1, x)) (hx' i) hx
      hi
    let v : ∀ a, (b (some (d i)) a).solutions := fun a => match a with
      | true => z x
      | false => τ (d i) (x' i)
    let y : Bool → Fin 3 → ℤˣ := fun a => cond a x (x' i)
    let w : Bool → List (Σ k, (p k).solutions) := fun a => cond a w₁ w₂
    have h5 : ∀ a, (b (some (d i)) a).point (v a) = fun _ => y a := by
      rintro (_ | _)
      exacts [hτ _ _, hz _]
    have h6 : ∀ a, Leads P (e (some (d i)) a, y a) (w a) (e (some (d i)) (!a), y (!a)) := by
      rintro (_ | _)
      exacts [hw₂, hw₁]
    have h7 := NetPiece.sign_eq_of_ring (A := fun _ => A) (c := fun _ => c) (q := b (some (d i)))
      (e := e (some (d i))) (z := v) (x := y) (w := w) hT hpr (fun k => (hp k).hasEnds) htr'
      (fun d => (hq' d).hasEnds) (fun d => τ d) hU (hbr _) (hb _) (h4 _ _) (h4 none fun _ => z x)
      (h1 _ v _ h5) (h1 none _ _ fun _ => hz _) h6 (hR i)
      (h3 _ v y h5 w h6 (by rintro (_ | _); exacts [hw₂', hw₁']))
      (h3 none (fun _ => z x) (fun _ => x) (fun _ => hz _) (fun _ => w₁ ++ w₂)
        (fun _ => hw₁.append hw₂) fun _ c hc => (List.mem_append.1 hc).elim (hw₁' c) (hw₂' c))
    rw [Units.val_inj, Fintype.prod_bool, Int.units_mul_self, mul_one] at h7
    exact h7.symm
  refine ⟨X none, k none false, (ho none).isPart false, (ho none).isConnected,
    (hX none false).2 _, (hX none false).1, ?_⟩
  have h5 : ∀ (v : ∀ a, (b none a).solutions) (x : Bool → Fin 3 → ℤˣ), (∀ a, z (x a) = v a) → ∀ a,
      (o none).point (ν none v) (a, 1) = x a ∧ (o none).point (ν none v) (a, -1) = x (!a) :=
    fun v x hx a => by
      rw [← (h2 a).1, ← (h2 a).2, (hν none v).1, (hν none v).1, ← hx, ← hx]
      exact ⟨congrFun (hz _) _, congrFun (hz _) _⟩
  have h6 : ∀ v, HasTrivialEnds (o none).half.toPiece.frame pairTwist (o none).half.time
      ((o none).value v).1 ∧ (∀ a, (o none).point v (a, 1) = (o none).point v (a, -1)) ∧
        (o none).point v (false, 1) 1 = (o none).point v (false, 1) 0 → ζ none v = s :=
    fun v ⟨hv, hv', hv''⟩ => by
      obtain ⟨v, rfl⟩ := (ν none).surjective v
      choose x hx using fun a => (hz' _).1 ((hν none v).2.1.1 hv a)
      have h6 : ∀ a, x a = x (!a) := fun a => (h5 v x hx a).1 ▸ (h5 v x hx a).2 ▸ hv' a
      rw [(h5 v x hx false).1] at hv''
      rw [← key _ hv'']
      congr 2
      funext a
      cases a
      · exact (hx false).symm
      · exact (hx true).symm.trans (congrArg z (h6 true))
  have h7 := h5 (fun _ => z 1) (fun _ => 1) fun _ => rfl
  exact hn none (fun _ => rfl) (hol none) (s := {v | _}) (fun v => Iff.rfl) ⟨ν none fun _ => z 1,
    (hν none _).2.1.2 fun a => (hz' _).2 ⟨1, rfl⟩, fun a => (h7 a).1.trans (h7 a).2.symm,
    (congrFun (h7 false).1 1).trans (congrFun (h7 false).1 0).symm⟩ fun v hv v' hv' =>
      (h6 v hv).trans (h6 v' hv').symm

end FurtherProofs.PropertyP
