/-
Surfaces of genus zero are told by their seams and by the regions along them.
-/
import Canon.Lemmas.ClarkMorrisonWalker.SeamedDisc

/-!
# Surfaces of genus zero with the same seams

Let the regions of a surface without dots map to those of another one with the same seams, so that
the region at each piece of boundary goes to the region there.  If the first surface has genus zero
and its Euler characteristic is not greater, then the two are homeomorphic: both have the same
boundary curves, so the second has no genus and as many regions.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_of_regions`.
-/

noncomputable section

namespace ClarkMorrisonWalker.DisorientedSurface

open Function Sum

variable {S T : DisorientedSmoothing} {f g : DisorientedSurface S T}

/-- A bijection of seams on the pieces of boundary. -/
def pieceEquiv (e : f.Seam ≃ g.Seam) : BoundaryPiece S T f.Seam ≃ BoundaryPiece S T g.Seam :=
  .sumCongr (.refl _) (.sumCongr (.refl _) (.prodCongr e (.refl _)))

/-- The regions share out the boundary curves. -/
theorem sum_natCard_boundaryCurve [Fintype f.Region] :
    ∑ r, Nat.card (f.BoundaryCurve r) = Nat.card (Quot (IntervalStep f.seamOf)) := by
  have : Finite (Quot (IntervalStep f.seamOf)) := Finite.of_surjective _ Quot.mk_surjective
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (Quot.lift f.regionOf f.regionOf_step)),
    Nat.card_sigma]
  exact Finset.sum_congr rfl fun r _ => Diagram.PD.natCard_quot_fibre _ f.regionOf_step r

/-- **Surfaces of genus zero are told by their seams and by the regions along them.** -/
theorem isHomeomorphic_of_regions (e : f.Seam ≃ g.Seam) (he : ∀ m, e (f.seamOf m) = g.seamOf m)
    (φ : f.Region → g.Region) (hφ : ∀ p, φ (f.regionOf p) = g.regionOf (pieceEquiv e p))
    (hg : Surjective g.regionOf) (hf : ∀ r, f.euler r = 2 - Nat.card (f.BoundaryCurve r))
    (hd : ∀ r, f.dots r = 0) (hd' : ∀ r, g.dots r = 0) (hχ : f.eulerChar ≤ g.eulerChar) :
    f.IsHomeomorphic g := by
  classical
  have := Fintype.ofFinite f.Region
  have := Fintype.ofFinite g.Region
  let E := pieceEquiv e
  have hE : ∀ p q, IntervalStep f.seamOf p q ↔ IntervalStep g.seamOf (E p) (E q) := fun p q => by
    have side : ∀ m b, E (sidePiece f.seamOf m b) = sidePiece g.seamOf m b := fun m b =>
      congrArg (fun z => (inr (inr (z, b)) : BoundaryPiece S T g.Seam)) (he m)
    refine or_congr (exists_congr fun x => ?_) (exists_congr fun x => ?_) <;>
      rw [← side, ← side, E.injective.eq_iff, E.injective.eq_iff]
  let C : Quot (IntervalStep f.seamOf) ≃ Quot (IntervalStep g.seamOf) := Quot.congr E hE
  choose G hG using g.exists_genus
  have hsurj : Surjective φ := fun r => by
    obtain ⟨p, rfl⟩ := hg r
    exact ⟨f.regionOf (E.symm p), (hφ _).trans (congrArg _ (E.apply_symm_apply p))⟩
  have hcard := Nat.card_le_card_of_surjective φ hsurj
  have h₁ : ∑ r, f.euler r = 2 * Nat.card f.Region - Nat.card (Quot (IntervalStep f.seamOf)) := by
    simp [hf, ← sum_natCard_boundaryCurve (f := f), mul_comm]
  have h₂ : ∑ r, g.euler r = 2 * Nat.card g.Region - 2 * ((∑ r, G r : ℕ) : ℤ) -
      Nat.card (Quot (IntervalStep g.seamOf)) := by
    simp [hG, ← sum_natCard_boundaryCurve (f := g), mul_comm, Finset.mul_sum]
  rw [eulerChar, eulerChar, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, h₁, h₂,
    Nat.card_congr C] at hχ
  have hbij := hsurj.bijective_of_nat_card_le (by omega)
  have hG0 : ∀ r, G r = 0 := fun r =>
    Finset.sum_eq_zero_iff.1 (show ∑ r, G r = 0 by omega) r (Finset.mem_univ r)
  refine ⟨e, .ofBijective φ hbij, he, hφ, fun r => ?_, fun r => (hd' _).trans (hd r).symm⟩
  rw [hG, hf, Equiv.ofBijective_apply, hG0, Nat.cast_zero, mul_zero, sub_zero]
  refine congrArg (fun n : ℕ => (2 : ℤ) - n) ?_
  refine (Diagram.PD.natCard_quot_fibre _ g.regionOf_step _).trans (.trans ?_
    (Diagram.PD.natCard_quot_fibre _ f.regionOf_step r).symm)
  refine (Nat.card_congr (C.subtypeEquiv (Quot.ind fun p => ?_))).symm
  exact hbij.1.eq_iff.symm.trans (iff_of_eq (congrArg (· = φ r) (hφ p)))

/-- A seam around a small disc keeps genus zero. -/
theorem euler_withSeamedDisc (hf : ∀ r, f.euler r = 2 - Nat.card (f.BoundaryCurve r)) (ρ : f.Region)
    (b : Bool) (r) : (f.withSeamedDisc ρ b).euler r =
      2 - Nat.card ((f.withSeamedDisc ρ b).BoundaryCurve r) := by
  refine Eq.trans ?_ (congrArg ((2 : ℤ) - ·) (f.natCard_curves_seamed ρ b r)).symm
  rcases r with _ | r
  · rfl
  · exact (congrArg (· - _) (hf r)).trans (sub_sub _ _ _)

/-- A seam around a small disc keeps the Euler characteristic. -/
theorem eulerChar_withSeamedDisc (ρ : f.Region) (b : Bool) :
    (f.withSeamedDisc ρ b).eulerChar = f.eulerChar := by
  classical
  have := Fintype.ofFinite f.Region
  refine congrArg (· - _) ?_
  refine (finsum_eq_sum_of_fintype (α := Option f.Region) _).trans ((Fintype.sum_option _).trans ?_)
  rw [finsum_eq_sum_of_fintype]
  refine (congrArg ((1 : ℤ) + ·)
    (Finset.sum_sub_distrib f.euler fun r => if ρ = r then 1 else 0)).trans ?_
  simp

/-- **A surface with two small discs more** is told by its seams and by the regions along them. -/
theorem ofSurface_eq_of_closedSeams {R : Type} [CommRing R] {ω : Rˣ} (e : f.Seam → g.Seam)
    (z z' : g.Seam) (hbij : Bijective (Sum.elim (Sum.elim e fun _ : Unit => z) fun _ : Unit => z'))
    (he : ∀ m, e (f.seamOf m) = g.seamOf m) (φ : f.Region → g.Region)
    (hφ : ∀ p, φ (f.regionOf p) = g.regionOf (Sum.map id (Sum.map id (Prod.map e id)) p))
    (b : Bool) (ρ ρ' : f.Region) (hρ : φ ρ = g.regionOf (inr (inr (z, !b))))
    (hρ' : φ ρ' = g.regionOf (inr (inr (z', !b))))
    (hg : Surjective g.regionOf) (hf : ∀ r, f.euler r = 2 - Nat.card (f.BoundaryCurve r))
    (hd : ∀ r, f.dots r = 0) (hd' : ∀ r, g.dots r = 0) (hχ : f.eulerChar ≤ g.eulerChar) :
    f.eulerChar = g.eulerChar ∧ (DisCob.ofSurface g : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      (((if b then ω else ω⁻¹ : Rˣ) ^ 2 : Rˣ) : R) • DisCob.ofSurface f := by
  let X := f.withSeamedDisc ρ b
  let X' := X.withSeamedDisc (some ρ') b
  have hX : X'.eulerChar = f.eulerChar :=
    (eulerChar_withSeamedDisc (f := X) (some ρ') b).trans (eulerChar_withSeamedDisc ρ b)
  have key : X'.IsHomeomorphic g := by
    refine isHomeomorphic_of_regions (.ofBijective _ hbij) he
      (fun r => r.elim (g.regionOf (inr (inr (z', b))))
        fun r => r.elim (g.regionOf (inr (inr (z, b)))) φ) ?_ hg
      (euler_withSeamedDisc (euler_withSeamedDisc hf ρ b) (some ρ') b) ?_ hd'
      (hX.trans_le hχ)
    · rintro (c | c | ⟨(y | _) | _, i⟩)
      · exact hφ (inl c)
      · exact hφ (inr (inl c))
      · exact hφ (inr (inr (y, i)))
      · cases b <;> cases i <;> first | rfl | exact hρ
      · cases b <;> cases i <;> first | rfl | exact hρ'
    · rintro (_ | _ | r)
      exacts [rfl, rfl, hd r]
  refine ⟨hX.symm.trans key.eulerChar_eq,
    (congrArg DisCob.ofCobordism (Quotient.sound key)).symm.trans ?_⟩
  refine (DisCob.ofSurface_withSeamedDisc X (some ρ') b).trans ?_
  rw [DisCob.ofSurface_withSeamedDisc f ρ b, smul_smul, pow_two, Units.val_mul]

section joins

variable {mate : EndMark S T → EndMark S T} (h : IsSeamPairing mate)
  {join : Piece S ⊕ Piece T → Piece S ⊕ Piece T → Prop}

/-- A function of the marks with one value at both ends of each seam has it at the mark that names
the seam. -/
theorem _root_.ClarkMorrisonWalker.IsSeamPairing.apply_seamOf {β : Type*} {F : EndMark S T → β}
    (hF : ∀ m, F (mate m) = F m) (m) : F (h.seamOf m).1 = F m := by
  rcases (h.seamOf_eq_iff m _).1 rfl with e | e
  · rw [← e]
  · conv_rhs => rw [e, hF]

/-- The regions of the surface of a pairing and joins, in a surface with these seams in which the
joined pieces lie on one region. -/
theorem exists_regionMap (hs : ∀ m, g.seamOf (mate m) = g.seamOf m)
    (hj : ∀ a b, join a b → g.regionOf (endPiece g.seamOf a) = g.regionOf (endPiece g.seamOf b)) :
    ∃ φ : (ofJoins h join).Region → g.Region,
      (∀ p, φ ((ofJoins h join).regionOf p) =
        g.regionOf (Sum.map id (Sum.map id (Prod.map (fun z => g.seamOf z.1) id)) p)) ∧
      ∀ a, φ ((ofJoins h join).regionOf (endPiece h.seamOf a)) =
        g.regionOf (endPiece g.seamOf a) := by
  have side : ∀ m b, (Sum.map id (Sum.map id (Prod.map (fun z => g.seamOf z.1) id))
      (sidePiece h.seamOf m b) : BoundaryPiece S T g.Seam) = sidePiece g.seamOf m b := fun m b =>
    congrArg (fun z => (inr (inr (z, b)) : BoundaryPiece S T g.Seam)) (h.apply_seamOf hs m)
  have piece : ∀ a, (Sum.map id (Sum.map id (Prod.map (fun z => g.seamOf z.1) id))
      (endPiece h.seamOf a) : BoundaryPiece S T g.Seam) = endPiece g.seamOf a := by
    rintro ((c | x) | (c | x))
    exacts [rfl, side _ _, rfl, side _ _]
  refine ⟨Quot.lift (fun p => g.regionOf (Sum.map id (Sum.map id (Prod.map (fun z => g.seamOf z.1)
    id)) p)) ?_, fun _ => rfl, fun a => congrArg g.regionOf (piece a)⟩
  rintro _ _ ((⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩) | ⟨a, b, hab, rfl, rfl⟩)
  · rw [side, side]
    exact g.regionOf_step _ _ (.inl ⟨x, rfl, rfl⟩)
  · rw [side, side]
    exact g.regionOf_step _ _ (.inr ⟨x, rfl, rfl⟩)
  · rw [piece, piece]
    exact hj a b hab

/-- The seams of a pairing are different seams of every surface that has them. -/
theorem injective_seamOf : Injective fun z : PairingSeam S T => g.seamOf z.1 := fun z z' e =>
  Subtype.ext (g.eq_of_seamOf_eq e (z.2.trans z'.2.symm))

/-- **A surface with the seams of a pairing and without further ones is the surface of the pairing**
if joined pieces lie on one region. -/
theorem ofJoins_isHomeomorphic (hs : ∀ m, g.seamOf (mate m) = g.seamOf m)
    (hj : ∀ a b, join a b → g.regionOf (endPiece g.seamOf a) = g.regionOf (endPiece g.seamOf b))
    (hz : ∀ z, ∃ m, g.seamOf m = z) (hg : Surjective g.regionOf) (hd : ∀ r, g.dots r = 0)
    (hχ : (ofJoins h join).eulerChar ≤ g.eulerChar) : (ofJoins h join).IsHomeomorphic g := by
  obtain ⟨φ, hφ, -⟩ := exists_regionMap h hs hj
  refine isHomeomorphic_of_regions (f := ofJoins h join)
    (.ofBijective _ ⟨injective_seamOf, fun z => ?_⟩) (h.apply_seamOf hs) φ hφ hg (fun _ => rfl)
    (fun _ => rfl) hd hχ
  obtain ⟨m, rfl⟩ := hz z
  exact ⟨h.seamOf m, h.apply_seamOf hs m⟩

/-- **A surface with the seams of a pairing and two closed ones** is the surface of the pairing up
to the factor of two small discs, if joined pieces lie on one region and each closed seam is next to
a region at an end. -/
theorem ofSurface_eq_smul_ofJoins {R : Type} [CommRing R] {ω : Rˣ}
    (hs : ∀ m, g.seamOf (mate m) = g.seamOf m)
    (hj : ∀ a b, join a b → g.regionOf (endPiece g.seamOf a) = g.regionOf (endPiece g.seamOf b))
    (z z' : g.Seam) (hne : z ≠ z') (hz : ∀ m, g.seamOf m ≠ z) (hz' : ∀ m, g.seamOf m ≠ z')
    (hall : ∀ y, (∃ m, g.seamOf m = y) ∨ y = z ∨ y = z') (b : Bool)
    (hb : ∃ a, g.regionOf (endPiece g.seamOf a) = g.regionOf (inr (inr (z, !b))))
    (hb' : ∃ a, g.regionOf (endPiece g.seamOf a) = g.regionOf (inr (inr (z', !b))))
    (hg : Surjective g.regionOf) (hd : ∀ r, g.dots r = 0)
    (hχ : (ofJoins h join).eulerChar ≤ g.eulerChar) :
    (ofJoins h join).eulerChar = g.eulerChar ∧
      (DisCob.ofSurface g : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
        (((if b then ω else ω⁻¹ : Rˣ) ^ 2 : Rˣ) : R) • DisCob.ofSurface (ofJoins h join) := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_regionMap h hs hj
  obtain ⟨a, ha⟩ := hb
  obtain ⟨a', ha'⟩ := hb'
  refine ofSurface_eq_of_closedSeams (f := ofJoins h join) (fun y => g.seamOf y.1) z z'
    ⟨?_, fun y => ?_⟩ (h.apply_seamOf hs) φ hφ b _ _ ((hφ' a).trans ha) ((hφ' a').trans ha') hg
    (fun _ => rfl) (fun _ => rfl) hd hχ
  · rintro ((y | _) | _) ((y' | _) | _) e
    exacts [congrArg _ (congrArg _ (injective_seamOf e)), (hz _ e).elim, (hz' _ e).elim,
      (hz _ e.symm).elim, rfl, (hne e).elim, (hz' _ e.symm).elim, (hne e.symm).elim, rfl]
  · rcases hall y with ⟨m, rfl⟩ | rfl | rfl
    exacts [⟨inl (inl (h.seamOf m)), h.apply_seamOf hs m⟩, ⟨inl (inr ()), rfl⟩, ⟨inr (), rfl⟩]

end joins

end ClarkMorrisonWalker.DisorientedSurface

end
