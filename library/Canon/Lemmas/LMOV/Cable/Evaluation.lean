/-
The coloured HOMFLY-PT invariants of a link as values of decorated bundles.
-/
import Canon.Homfly.Coloured
import Canon.Lemmas.Homfly.SymmetricColoured.SatelliteValue
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.LMOV.Assembly.BundledMoments
import Canon.Lemmas.LMOV.Cable.LinkWord
import Canon.Lemmas.LMOV.Cable.SkeinValue
import Canon.Lemmas.LMOV.Congruence.YoungElement
import Canon.Lemmas.QuantumInvariant.LinkValueExists
import Canon.Lemmas.QuantumInvariant.LinkValueUnique
import Canon.Lemmas.QuantumInvariant.TypeACabling.ColouredValue

/-!
# Coloured invariants as values of cabled words

A link has a word of self-writhe zero on every component.  The function that takes a tuple of
colours to the value of this word, with bundles as large as the colours and one primitive
idempotent of the colour on each component, is the family of coloured HOMFLY-PT invariants of the
link: at `a = q ^ N` the state sum of type `A` is the skein value of the cable with the
idempotents of Aiston and Morton, the power from the linking numbers is the exponent sum of the
cable, and the value commutes with specialisation.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Cable.isColouredHomfly_colouredValue`: the values are the coloured invariants.
* `LMOV.Cable.exists_isColouredHomfly_colouredValue`: every link has such a word.
-/

noncomputable section

namespace LMOV.Cable

open Braid LMOV.Configuration Congruence HeckeAlgebraB HeckeAlgebraB.ContentRep QuantumGroup
open Homfly (AQField linkingCorrection circleValue heckeParam)
open Homfly.SymColour (Specialises powHom specRing specValue)
open QuantumInvariant (hX hV hS)
open scoped Manifold

variable {k : ℕ}

/-- The colour of a class: that of the component with the same number. -/
def colourAt (A : Fin k → YoungDiagram) (c : ℕ) : YoungDiagram :=
  if h : c < k then A ⟨c, h⟩ else ⊥

/-- The colour of a component. -/
theorem colourAt_val (A : Fin k → YoungDiagram) (c : Fin k) : colourAt A c = A c :=
  dif_pos c.isLt

/-- A labelled word with bundles of the sizes of the colours. -/
abbrev colouredBundled (m : ℕ) (word : List (ℕ × Bool)) (lab : ℕ → ℕ)
    (A : Fin k → YoungDiagram) : Bundled :=
  ⟨m, word, lab, fun c => (colourAt A c).card⟩

/-- The square of `q` is admissible. -/
theorem admissible_q_sq : Admissible (AQField.q ^ 2) :=
  pow_two AQField.q ▸
    (Homfly.admissible_and_injective_eval₂ Homfly.SymColour.transcendental_q).1

/-- The value of a labelled word coloured by `A`: bundles of the sizes of the colours, a primitive
idempotent of the colour on each class, at `v = a⁻¹` and `s = q`. -/
def colouredValue (m : ℕ) (word : List (ℕ × Bool)) (lab : ℕ → ℕ)
    (A : Fin k → YoungDiagram) : AQField :=
  let B := colouredBundled m word lab A
  B.value AQField.q (circleValue AQField.a⁻¹ AQField.q) (heckeParam AQField.a⁻¹ AQField.q)
    (B.strands B.classes) (fun c => shapeIdem admissible_q_sq (B.size c) (colourAt A c)) B.classes

/-- The parameter of `ℚ(s)`. -/
def rankParam : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- The value at a rank is the value under the substitution `a = u ^ N`, `q = u`. -/
theorem hasValueAtRank_of_specialises {n : ℕ} {x : AQField} {y : RatFunc ℚ}
    (h : Specialises (powHom (rankParam ^ (n + 1)) ((n + 1 : ℕ) : ℤ)) x y) :
    Homfly.HasValueAtRank (n + 1) x y := by
  have e : Homfly.atRank (n + 1) = powHom (rankParam ^ (n + 1)) ((n + 1 : ℕ) : ℤ) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [Homfly.atRank, powHom, MvPolynomial.aeval_X, MvPolynomial.aeval_X, zpow_natCast]
    fin_cases i <;> simp [rankParam, ← pow_mul]
  rw [Homfly.HasValueAtRank, e]
  exact h

/-! ### Base change -/

/-- The idempotents of the shapes commute with homomorphisms of the ground ring. -/
theorem mapHk_shapeIdem {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (s : Rˣ)
    (ht : Admissible (s ^ 2)) (ht' : Admissible (Units.map (f : R →* R') s ^ 2)) (m : ℕ)
    (A : YoungDiagram) : mapHk f s m (shapeIdem ht m A) = shapeIdem ht' m A := by
  have key : ∀ {t' : R'ˣ} (_ : Units.map (f : R →* R') (s ^ 2) = t') (h' : Admissible t')
      (G : Hk s m →+* HeckeAlgebraB R' ((t' : R') - 1) (t' : R') m)
      (_ : ∀ i, G (T _ _ i) = T _ _ i)
      (_ : ∀ r, G (algebraMap R _ r) = algebraMap R' _ (f r)) (U : YoungDiagram.Std m),
      G (matUnit ht U U) = matUnit h' U U := by
    rintro t' rfl h' G hT hr U
    rw [show G = mapUnit f (s ^ 2) m from RingHom.ext fun x => by
      induction x using HeckeAlgebraB.induction_on with
      | scalar r => rw [hr, mapUnit_algebraMap]
      | gen i => rw [hT, mapUnit_T]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | mul x y hx hy => rw [map_mul, map_mul, hx, hy], mapUnit_matUnit]
  rw [shapeIdem, shapeIdem]
  split_ifs with h
  · exact key (map_pow _ s 2) ht' _ (mapHk_T f s m) (mapHk_algebraMap f s m) _
  · exact map_zero _

/-- The values with idempotents of shapes commute with homomorphisms of the ground ring. -/
theorem map_value_shapeIdem {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    (B : Bundled) (N : ℕ) (S : Finset ℕ) (col : ℕ → YoungDiagram) {s : Rˣ}
    (ht : Admissible (s ^ 2)) {s' : R'ˣ} (hs : Units.map (f : R →* R') s = s')
    (ht' : Admissible (s' ^ 2)) (c p : R) :
    f (B.value s c p N (fun i => shapeIdem ht (B.size i) (col i)) S) =
      B.value s' (f c) (f p) N (fun i => shapeIdem ht' (B.size i) (col i)) S := by
  subst hs
  rw [Bundled.map_value]
  simp only [mapHk_shapeIdem f s ht ht']

/-- The skein class at `x = 1` of a combination of braids has the class of the crossings as
image. -/
theorem skeinToHecke_one_braidSkeinClass {K : Type*} [Field K] (s : Kˣ) (m : ℕ)
    (a : MonoidAlgebra K (BraidGroup m)) :
    Homfly.skeinToHecke 1 s m
        (Homfly.braidSkeinClass ((1 : Kˣ) : K)⁻¹ ((s : K) - (s : K)⁻¹) m a) =
      crossClass s m a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g r =>
    rw [Homfly.braidSkeinClass_single, map_smul, Homfly.skeinToHecke_ofBraid,
      skeinBraidHom_one_eq_crossHom, crossClass_single]

/-! ### The exponent sum of the cable -/

section Link

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {m : ℕ}
  {w : List (Fin (m - 1) × Bool)} {e : Fin k → ReshetikhinTuraev.Component w}
  {lab : Fin m → Fin k}

/-- **The exponent sum of the coloured cable** is the correction by the linking numbers plus the
framing of each component times the square of its colour's size. -/
theorem braidExp_wordBraid_colouredBundled {φ : Fin k → ℤ}
    (hfc : IsFramedClosure w ⟨L.toSphere, φ⟩ e)
    (he : ∀ x, e (lab x) = ReshetikhinTuraev.Component.mk w x) (A : Fin k → YoungDiagram) {N : ℕ}
    (hN : (colouredBundled m (natWord w) (natLab lab) A).strands
      (colouredBundled m (natWord w) (natLab lab) A).classes ≤ N) :
    Homfly.SymColour.braidExp (wordBraid N (natWord w)
        ((colouredBundled m (natWord w) (natLab lab) A).sizes
          (colouredBundled m (natWord w) (natLab lab) A).classes)) =
      linkingCorrection L A + ∑ c, φ c * (A c).card ^ 2 := by
  set B := colouredBundled m (natWord w) (natLab lab) A
  set E := Equiv.ofBijective e hfc.bijective
  have hsz : (fun a : Fin m => (B.sizes B.classes a : ℤ)) =
      (fun j => ((A (E.symm j)).card : ℤ)) ∘ ReshetikhinTuraev.Component.mk w := funext fun a => by
    have hmem : B.lab a ∈ B.classes := Finset.mem_image_of_mem _ (Finset.mem_range.2 a.isLt)
    rw [Bundled.sizes_eq_size a.isLt hmem, Function.comp_apply,
      show E.symm (ReshetikhinTuraev.Component.mk w a) = lab a from
        E.symm_apply_eq.2 (he a).symm]
    show (((colourAt A (natLab lab a)).card : ℕ) : ℤ) = _
    rw [natLab_val, colourAt_val]
  rw [braidExp_wordBraid w _ hN, hsz, linkingCorrection]
  refine (weightedExponent_mul_eq_sum (fun z : ℤ => z) w _).trans ?_
  rw [← E.sum_comp]
  simp only [← E.sum_comp, E.symm_apply_apply]
  set G : Fin k → Fin k → ℤ := fun i j => L.linkingNumber i j * (A i).card * (A j).card with hG
  have h1 : ∀ i j, ((A i).card : ℤ) * (A j).card *
      ReshetikhinTuraev.linkingMatrix w (E i) (E j) =
        ((if i < j then G i j else 0) + if j < i then G i j else 0) +
          if i = j then φ i * ((A i).card : ℤ) ^ 2 else 0 := fun i j => by
    rw [show ReshetikhinTuraev.linkingMatrix w (E i) (E j) =
      L.toSphere.linkingMatrix φ i j from (hfc.linkingMatrix_apply i j).symm]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [if_pos h, if_neg h.not_gt, if_neg h.ne, Knot.Link.linkingMatrix_apply_of_ne _ _ h.ne,
        Knot.Link.sphereLinkingNumber_toSphere, hG, add_zero, add_zero]
      ring
    · simp only [lt_self_iff_false, if_false, if_true, add_zero, zero_add,
        Knot.Link.linkingMatrix_apply_self]
      ring
    · rw [if_pos h, if_neg h.not_gt, if_neg h.ne', Knot.Link.linkingMatrix_apply_of_ne _ _ h.ne',
        Knot.Link.sphereLinkingNumber_toSphere, hG, zero_add, add_zero]
      ring
  have hsymm : ∀ i j, G i j = G j i := fun i j => by
    rw [hG]
    simp only [← Knot.Link.sphereLinkingNumber_toSphere L,
      Knot.Link.sphereLinkingNumber_symm L.toSphere i j]
    ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm (f := fun i j => if j < i then G i j else 0), two_mul]
  simp only [← hsymm]
  rfl

/-! ### The value at a rank -/

/-- The labelled word of a framed closure is valid with any colours. -/
theorem isValid_colouredBundled (hlab : ∀ x, lab (strandPerm w x) = lab x)
    (hcyc : ∀ x y, lab x = lab y → (strandPerm w).SameCycle x y) (A : Fin k → YoungDiagram) :
    (colouredBundled m (natWord w) (natLab lab) A).IsValid where
  isWordOn := isWordOn_natWord w
  lab_perm _ hp := natLab_wordPerm hlab hp
  sameCycle p hp q hq h := by
    refine sameCycle_natWord (a := ⟨p, hp⟩) (b := ⟨q, hq⟩) (hcyc _ _ (Fin.ext ?_))
    simpa only [natLab_of_lt lab hp, natLab_of_lt lab hq] using h

/-- **The invariant of `sl_(n + 1)` of the framed link times the power of the exponent sum of the
cable is the value of the coloured word at `a = u ^ (n + 1)`, `q = u`.** -/
theorem zpow_mul_linkValue_eq_value {φ : Fin k → ℤ}
    (hfc : IsFramedClosure w ⟨L.toSphere, φ⟩ e)
    (hlab : ∀ x, lab (strandPerm w x) = lab x)
    (he : ∀ x, e (lab x) = ReshetikhinTuraev.Component.mk w x) (hsurj : ∀ c, ∃ x, lab x = c)
    (hcyc : ∀ x y, lab x = lab y → (strandPerm w).SameCycle x y) (A : Fin k → YoungDiagram)
    {n : ℕ} (hA : ∀ c, (A c).colLen 0 ≤ n + 1) {y : RatFunc ℚ}
    (hy : QuantumInvariant.IsLinkValue (CartanDatum.typeA n) rankParam
      ⟨L.toSphere, φ⟩
      (fun c i => ((A c).rowLen i : ℤ) - (A c).rowLen ((i : ℕ) + 1)) y)
    (ht : Admissible ((hS rankParam n : (RatFunc ℚ)ˣ) ^ 2)) :
    (RatFunc.X : RatFunc ℚ) ^ Homfly.SymColour.braidExp
          (wordBraid ((colouredBundled m (natWord w) (natLab lab) A).strands
              (colouredBundled m (natWord w) (natLab lab) A).classes) (natWord w)
            ((colouredBundled m (natWord w) (natLab lab) A).sizes
              (colouredBundled m (natWord w) (natLab lab) A).classes)) * y =
      (colouredBundled m (natWord w) (natLab lab) A).value (hS rankParam n)
        (circleValue (hV rankParam n) (hS rankParam n))
        (heckeParam (hV rankParam n) (hS rankParam n))
        ((colouredBundled m (natWord w) (natLab lab) A).strands
          (colouredBundled m (natWord w) (natLab lab) A).classes)
        (fun c => shapeIdem ht ((colourAt A c).card) (colourAt A c))
        (colouredBundled m (natWord w) (natLab lab) A).classes := by
  classical
  set B := colouredBundled m (natWord w) (natLab lab) A with hBdef
  set t : (RatFunc ℚ)ˣ := rankParam
  set x := hX t
  set v := hV t n
  set s := hS t n
  have htr : @Transcendental ℤ (RatFunc ℚ) _ _ (Ring.toIntAlgebra _) (t : RatFunc ℚ) :=
    Homfly.SymColour.transcendental_t.1
  have hs : @Transcendental ℤ (RatFunc ℚ) _ _ (Ring.toIntAlgebra _) (s : RatFunc ℚ) :=
    (Homfly.transcendental_int_unit_pow htr).1 (n + 1) n.succ_pos
  have hB : B.IsValid := isValid_colouredBundled hlab hcyc A
  choose f hf using hsurj
  have hlabf : ∀ c, natLab lab (f c) = c := fun c => by rw [natLab_val, hf]
  have hconst : ∀ a b, (strandPerm w).SameCycle a b → lab a = lab b := fun a b h =>
    labelling_eq_of_sameCycle hlab h
  have hfu : ∀ a, ∃! c, (strandPerm w).SameCycle (f c) a := fun a =>
    ⟨lab a, hcyc _ _ (hf _), fun c h => (hf c).symm.trans (hconst _ _ h)⟩
  set lam : Fin k → YoungDiagram := fun c => colourAt A (natLab lab (f c))
  have hlam : lam = A := funext fun c => by
    show colourAt A (natLab lab (f c)) = A c
    rw [hlabf, colourAt_val]
  -- the scalars of the quasi-idempotents at `x = 1`
  have hone : ∀ μ : YoungDiagram, ∃ α : RatFunc ℚ,
      Homfly.braidSkeinClass ((1 : (RatFunc ℚ)ˣ) : RatFunc ℚ)⁻¹
            ((s : RatFunc ℚ) - (s : RatFunc ℚ)⁻¹) _ (Homfly.aistonMortonSum 1 s μ) *
          Homfly.braidSkeinClass ((1 : (RatFunc ℚ)ˣ) : RatFunc ℚ)⁻¹
            ((s : RatFunc ℚ) - (s : RatFunc ℚ)⁻¹) _ (Homfly.aistonMortonSum 1 s μ) =
        α • Homfly.braidSkeinClass ((1 : (RatFunc ℚ)ˣ) : RatFunc ℚ)⁻¹
            ((s : RatFunc ℚ) - (s : RatFunc ℚ)⁻¹) _ (Homfly.aistonMortonSum 1 s μ) := fun μ => by
    obtain ⟨-, α, -, hα⟩ := Homfly.exists_smul_mul_self (1 : (RatFunc ℚ)ˣ) s
      (z := (s : RatFunc ℚ) - ((s⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) rfl hs μ
    exact ⟨α, Homfly.braidSkeinClass_mul_self_of_eq _ (Units.val_inv_eq_inv_val _).symm
      (by rw [Units.val_inv_eq_inv_val]) hα⟩
  choose α hα using hone
  -- the state sum
  obtain ⟨ht0, -, -, -, -, N', ρ, col, hρ, hcol, w₀, hw₀, -⟩ := id hy
  set sz : Fin m → ℕ := fun a => B.size (B.lab a)
  have hM : ∑ a, sz a = B.strands B.classes := by
    rw [Bundled.strands, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun a _ => (Bundled.sizes_eq_size a.isLt
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 a.isLt))).symm
  have hszf : ∀ c a, (strandPerm w).SameCycle (f c) a → sz a = (lam c).cells.card := fun c a h => by
    show (colourAt A (natLab lab a)).card = _
    rw [natLab_val, ← hconst _ _ h, ← natLab_val lab (f c)]
  have hbv := QuantumInvariant.braidValue_eq_skeinTrace_aistonMorton t htr hρ hw₀ w lam
    (fun c => by rw [hlam]; exact hA c) (fun c => by rw [hlam]; exact hcol c) f hfu sz hszf hM
    (fun c => α (lam c))
    fun c => Homfly.SymColour.mul_self_of_mul_self_one x s hs (lam c) (hα (lam c))
  have hy' : QuantumInvariant.IsLinkValue (CartanDatum.typeA n) t ⟨L.toSphere, φ⟩
      (fun c i => ((A c).rowLen i : ℤ) - (A c).rowLen ((i : ℕ) + 1))
      (QuantumInvariant.IsLinkValue.braidValue (CartanDatum.typeA n) t ρ col
        (braiding (CartanDatum.typeA n) t ρ ρ w₀) w fun c ν =>
        if ∃ c', e c' = c ∧ (fun i : Fin n => ((A c').rowLen i : ℤ) -
          (A c').rowLen ((i : ℕ) + 1)) = ν then 1 else 0) :=
    ⟨ht0, m, w, e, hfc, N', ρ, col, hρ, hcol, w₀, hw₀, rfl⟩
  have hef : ∀ c, e c = ReshetikhinTuraev.Component.mk w (f c) := fun c => by
    rw [← he (f c), hf]
  have hval : y = Homfly.skeinTrace x v s (B.strands B.classes)
      ((List.ofFn fun c => Homfly.SkeinAlgebra.shiftAlg _ _
          (cableOffset sz (Equiv.refl _) (f c))
          (show cableOffset sz (Equiv.refl _) (f c) + (lam c).cells.card ≤ B.strands B.classes
            from hszf c (f c) (Equiv.Perm.SameCycle.refl _ _) ▸ cableOffset_add_le hM _ _)
          ((α (lam c))⁻¹ • Homfly.braidSkeinClass (x : RatFunc ℚ)⁻¹
            ((s : RatFunc ℚ) - (s : RatFunc ℚ)⁻¹) _ (Homfly.aistonMortonSum x s (lam c)))).prod *
        Homfly.SkeinAlgebra.ofBraid _ _ (cableBraid sz hM w (Equiv.refl _))) := by
    rw [hy.unique hy']
    refine Eq.trans (congrArg _ (funext fun c => funext fun ν => if_congr ?_ rfl rfl)) hbv
    simp only [hef, hlam]
  -- the power of the parameter of the curl
  set E := Homfly.SymColour.braidExp
    (wordBraid (B.strands B.classes) (natWord w) (B.sizes B.classes))
  have hexp : Homfly.SymColour.braidExp (cableBraid sz hM w (Equiv.refl _)) = E := by
    rw [cableBraid_eq_wordBraid sz hM w (Equiv.refl _) (B.sizes B.classes) fun p =>
      Bundled.sizes_eq_size p.isLt (Finset.mem_image_of_mem _ (Finset.mem_range.2 p.isLt))]
    rfl
  have hval1 : y = (x : RatFunc ℚ) ^ E *
      Homfly.skeinTrace 1 v s (B.strands B.classes)
        ((List.ofFn fun c => Homfly.SkeinAlgebra.shiftAlg _ _
            (cableOffset sz (Equiv.refl _) (f c))
            (show cableOffset sz (Equiv.refl _) (f c) + (lam c).cells.card ≤ B.strands B.classes
              from hszf c (f c) (Equiv.Perm.SameCycle.refl _ _) ▸ cableOffset_add_le hM _ _)
            ((α (lam c))⁻¹ • Homfly.braidSkeinClass ((1 : (RatFunc ℚ)ˣ) : RatFunc ℚ)⁻¹
              ((s : RatFunc ℚ) - (s : RatFunc ℚ)⁻¹) _ (Homfly.aistonMortonSum 1 s (lam c)))).prod *
          Homfly.SkeinAlgebra.ofBraid _ _ (cableBraid sz hM w (Equiv.refl _))) := by
    rw [hval]
    simp only [← map_smul (Homfly.braidSkeinClass _ _ _)]
    rw [← Homfly.braidSkeinClass_cableProd, ← Homfly.braidSkeinClass_cableProd,
      Homfly.SymColour.skeinTrace_eq_skeinTrace_one, map_mul, map_list_prod, List.map_ofFn,
      Homfly.SymColour.scaleTwist_single, one_mul, hexp]
    simp only [Function.comp_def, Homfly.SymColour.scaleTwist_shift, map_smul,
      Homfly.SymColour.scaleTwist_aistonMortonSum]
    rw [← smul_eq_mul (α := RatFunc ℚ), ← map_smul, ← map_smul, ← mul_smul_comm,
      MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hval1, ← mul_assoc, ← mul_zpow,
    show (RatFunc.X : RatFunc ℚ) * (x : RatFunc ℚ) = 1 from
      t.mul_inv, one_zpow, one_mul]
  -- the Hecke algebra
  set D : ∀ c, Hk s (B.size c) := fun c =>
    (α (colourAt A c))⁻¹ • crossClass s (colourAt A c).cells.card
      (Homfly.aistonMortonSum 1 s (colourAt A c))
  refine (Bundled.skeinTrace_eq_value v s hB (w := w) rfl f
    (fun a => ⟨lab a, (hlabf (lab a)).trans (natLab_val lab a).symm, fun c h => Fin.ext ?_⟩)
    _ D (fun c => ?_) hM fun c => ?_).trans ?_
  · exact (hlabf c).symm.trans (h.trans (natLab_val lab a))
  · rw [map_smul, skeinToHecke_one_braidSkeinClass]
  · exact cableOffset_add_le hM _ _
  refine Bundled.value_eq_of_blockTrace_eq s _ _ ht hB le_rfl subset_rfl fun c _ ν _ => ?_
  set μ := colourAt A c
  have h := blockTrace_crossClass_aistonMortonSum s hs ht μ
    (Homfly.braidSkeinClass_mul_self_of_eq _ (Units.val_inv_eq_inv_val _)
      (by rw [Units.val_inv_eq_inv_val]) (hα μ)) ν
  refine h.trans ?_
  obtain ⟨U, hU, eU⟩ := exists_shapeIdem_eq ht (m := μ.cells.card) (A := μ) rfl
  show _ = Matrix.blockTrace (seminormalRep ht μ.cells.card (shapeIdem ht μ.cells.card μ))
    YoungDiagram.Std.shape ν
  rw [eU, seminormalRep_matUnit ht rfl, Matrix.blockTrace]
  split_ifs with hν
  · rw [Finset.sum_eq_single_of_mem U (Finset.mem_filter.2 ⟨Finset.mem_univ _, hU.trans hν⟩)
      fun W _ hW => Matrix.single_apply_of_ne _ _ _ _ _ fun hc => hW hc.1.symm,
      Matrix.single_apply_same]
  · exact (Finset.sum_eq_zero fun W hW => Matrix.single_apply_of_ne _ _ _ _ _
      fun hc => hν (by rw [← hU, hc.1]; exact (Finset.mem_filter.1 hW).2)).symm

end Link

/-! ### Specialisation -/

/-- **The value of a coloured word at `a = u ^ (n + 1)`, `q = u`** is its value there. -/
theorem specialises_colouredValue (m : ℕ) (word : List (ℕ × Bool)) (lab : ℕ → ℕ)
    (A : Fin k → YoungDiagram) (n : ℕ) (ht : Admissible ((hS rankParam n : (RatFunc ℚ)ˣ) ^ 2)) :
    Specialises (powHom (rankParam ^ (n + 1)) ((n + 1 : ℕ) : ℤ)) (colouredValue m word lab A)
      ((colouredBundled m word lab A).value (hS rankParam n)
        (circleValue (hV rankParam n) (hS rankParam n))
        (heckeParam (hV rankParam n) (hS rankParam n))
        ((colouredBundled m word lab A).strands (colouredBundled m word lab A).classes)
        (fun c => shapeIdem ht ((colourAt A c).card) (colourAt A c))
        (colouredBundled m word lab A).classes) := by
  set t : (RatFunc ℚ)ˣ := rankParam
  set φ := powHom (t ^ (n + 1)) ((n + 1 : ℕ) : ℤ)
  have htr : @Transcendental ℤ (RatFunc ℚ) _ _ (Ring.toIntAlgebra _) (t : RatFunc ℚ) :=
    Homfly.SymColour.transcendental_t.1
  obtain ⟨hpow, hne⟩ := Homfly.transcendental_int_unit_pow htr
  have hs' : Specialises φ (AQField.q : AQField) ((hS t n : (RatFunc ℚ)ˣ) : RatFunc ℚ) :=
    Homfly.SymColour.specialises_q _ _
  have hv' : Specialises φ ((AQField.a⁻¹ : AQFieldˣ) : AQField)
      ((hV t n : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    have h := Homfly.SymColour.specialises_zpow_mul (t ^ (n + 1)) ((n + 1 : ℕ) : ℤ) (-1) 0
    have e1 : AQField.a ^ (-1 : ℤ) * AQField.q ^ (0 : ℤ) = (AQField.a⁻¹ : AQFieldˣ) := by simp
    have e2 : (t ^ (n + 1)) ^ (((n + 1 : ℕ) : ℤ) * -1 + 0) = hV t n := by
      rw [add_zero, mul_neg, mul_one, zpow_neg, zpow_natCast, ← pow_mul]
      simp [hV, sq]
    rwa [e1, e2] at h
  have hz : ((hS t n : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      ((hS t n : (RatFunc ℚ)ˣ) : RatFunc ℚ)⁻¹ ≠ 0 := by
    rw [← Units.val_inv_eq_inv_val]
    exact Homfly.SymColour.sub_inv_ne_zero_of_transcendental (hpow (n + 1) n.succ_pos)
  have hv2 : 1 - ((hV t n : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 ≠ 0 := by
    intro h
    refine hne ((n + 1) * (n + 1) * 2) (by positivity) (inv_eq_one.1 ?_)
    rw [← sub_eq_zero.1 h |>.symm, pow_mul, hV, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, inv_pow]
    ring
  have hc : Specialises φ (circleValue AQField.a⁻¹ AQField.q)
      (circleValue (hV t n) (hS t n)) :=
    ((hv'.inv (Units.ne_zero _)).sub hv').div (hs'.sub (hs'.inv (Units.ne_zero _))) hz
  have hp : Specialises φ (heckeParam AQField.a⁻¹ AQField.q) (heckeParam (hV t n) (hS t n)) :=
    (hs'.mul (hs'.sub (hs'.inv (Units.ne_zero _)))).div
      (Specialises.one.sub (by simpa only [sq] using hv'.mul hv')) hv2
  obtain ⟨sΛ, hsF, hsK⟩ := Homfly.SymColour.exists_specUnit hs'
  have htΛ : Admissible (sΛ ^ 2) := fun i =>
    Homfly.SymColour.isUnit_of_specValue_ne_zero φ (by
      rw [map_qnum, map_pow, hsK]
      exact (ht i).ne_zero)
  have key := Homfly.SymColour.specialises_specValue φ
    ((colouredBundled m word lab A).value sΛ ⟨_, _, hc⟩ ⟨_, _, hp⟩
      ((colouredBundled m word lab A).strands (colouredBundled m word lab A).classes)
      (fun c => shapeIdem htΛ ((colouredBundled m word lab A).size c) (colourAt A c))
      (colouredBundled m word lab A).classes)
  have eF := map_value_shapeIdem (specRing φ).subtype (colouredBundled m word lab A)
    ((colouredBundled m word lab A).strands (colouredBundled m word lab A).classes)
    (colouredBundled m word lab A).classes (colourAt A) htΛ hsF admissible_q_sq
    ⟨_, _, hc⟩ ⟨_, _, hp⟩
  have eK := map_value_shapeIdem (specValue φ) (colouredBundled m word lab A)
    ((colouredBundled m word lab A).strands (colouredBundled m word lab A).classes)
    (colouredBundled m word lab A).classes (colourAt A) htΛ hsK ht
    ⟨_, _, hc⟩ ⟨_, _, hp⟩
  rw [show (specValue φ) ⟨_, _, hc⟩ = _ from
      (Homfly.SymColour.specialises_specValue φ ⟨_, _, hc⟩).unique hc,
    show (specValue φ) ⟨_, _, hp⟩ = _ from
      (Homfly.SymColour.specialises_specValue φ ⟨_, _, hp⟩).unique hp] at eK
  rw [eK] at key
  rw [show colouredValue m word lab A = _ from eF.symm]
  exact key

/-! ### The coloured invariants -/

/-- **The values of the word of a link are its coloured HOMFLY-PT invariants.** -/
theorem isColouredHomfly_colouredValue {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {m : ℕ}
    {w : List (Fin (m - 1) × Bool)} {e : Fin k → ReshetikhinTuraev.Component w}
    {lab : Fin m → Fin k} (hfc : IsFramedClosure w ⟨L.toSphere, fun _ => 0⟩ e)
    (hlab : ∀ x, lab (strandPerm w x) = lab x)
    (he : ∀ x, e (lab x) = ReshetikhinTuraev.Component.mk w x) (hsurj : ∀ c, ∃ x, lab x = c)
    (hcyc : ∀ x y, lab x = lab y → (strandPerm w).SameCycle x y) :
    Homfly.IsColouredHomfly L fun A => colouredValue m (natWord w) (natLab lab) A := by
  intro A
  filter_upwards [Filter.eventually_ge_atTop (∑ c, (A c).colLen 0)] with n hn
  have htr : @Transcendental ℤ (RatFunc ℚ) _ _ (Ring.toIntAlgebra _)
      (rankParam : RatFunc ℚ) := Homfly.SymColour.transcendental_t.1
  obtain ⟨y, hy⟩ := QuantumInvariant.exists_isLinkValue (CartanDatum.typeA n) rankParam
    (CartanDatum.isFiniteType_typeA n)
    (QuantumInvariant.not_isOfFinOrder_of_transcendental rankParam htr)
    ⟨L.toSphere, fun _ => 0⟩
    (fun c i => ((A c).rowLen i : ℤ) - (A c).rowLen ((i : ℕ) + 1))
    (fun c => Homfly.SymColour.isDominant_rows (A c) n)
  refine ⟨y, hy, hasValueAtRank_of_specialises ?_⟩
  have ht : Admissible ((hS rankParam n : (RatFunc ℚ)ˣ) ^ 2) :=
    pow_two (hS rankParam n : (RatFunc ℚ)ˣ) ▸ (Homfly.admissible_and_injective_eval₂
      ((Homfly.transcendental_int_unit_pow htr).1 (n + 1) n.succ_pos)).1
  have hexp := braidExp_wordBraid_colouredBundled hfc he A le_rfl
  simp only [zero_mul, Finset.sum_const_zero, add_zero] at hexp
  rw [← hexp, zpow_mul_linkValue_eq_value hfc hlab he hsurj hcyc A (fun c => ?_) hy ht]
  · exact specialises_colouredValue m _ _ A n ht
  · have := Finset.single_le_sum (f := fun c => (A c).colLen 0) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c)
    omega

/-- **Every link has a word of self-writhe zero whose values with the idempotents of the colours
are its coloured HOMFLY-PT invariants.** -/
theorem exists_isColouredHomfly_colouredValue
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ (m : ℕ) (word : List (ℕ × Bool)) (lab : ℕ → ℕ),
      (∀ A : Fin k → YoungDiagram, (colouredBundled m word lab A).IsValid) ∧
      (∀ p < m, lab p < k) ∧ (∀ c < k, ∃ p < m, lab p = c) ∧
      (∀ c < k, classWrithe c c word lab = 0) ∧
      Homfly.IsColouredHomfly L fun A => colouredValue m word lab A := by
  obtain ⟨m, w, e, hfc⟩ :=
    Knot.IntFramedLink.exists_isFramedClosure ⟨L.toSphere, fun _ => 0⟩
  obtain ⟨lab, hlab, he, hsurj, hcyc⟩ := exists_labels hfc
  refine ⟨m, natWord w, natLab lab, isValid_colouredBundled hlab hcyc, fun p hp => ?_,
    fun c hc => ?_, fun c hc => classWrithe_natWord_eq_zero hfc he (c := ⟨c, hc⟩) rfl,
    isColouredHomfly_colouredValue hfc hlab he hsurj hcyc⟩
  · rw [natLab_of_lt lab hp]
    exact Fin.isLt _
  · obtain ⟨x, hx⟩ := hsurj ⟨c, hc⟩
    exact ⟨x, x.isLt, by rw [natLab_val, hx]⟩

end LMOV.Cable

end
