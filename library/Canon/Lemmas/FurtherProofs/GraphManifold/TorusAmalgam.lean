/-
The extension of left orders to amalgams along tori.
-/
import Canon.Lemmas.OrderedGroup.Cone
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeSlopes
import Canon.Lemmas.FurtherProofs.GraphManifold.NodeGroup
import Canon.Lemmas.FurtherProofs.GraphManifold.OrderExtension
import Canon.OrderedGroup.Orderable

/-!
# Left orders of amalgams along tori

If left orders with given slopes extend from some tori to a group, and from one torus to a second
group, and the slopes match under the gluing, then left orders extend from the tori of the first
group to the amalgam of the two.

## Main results

* `GraphManifold.HasExtension.amalgam`: the extension of orders is inherited by an amalgam.
* `GraphManifold.HasExtension.leftOrderable`: the group is left-orderable.
-/

open Group Function Monoid
open scoped OnePoint Pointwise

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

/-! ### Sides of lines under a gluing -/

/-- The functional on the plane of a torus that vanishes on the line of the slope `s`. -/
def slopeForm : OnePoint ℝ → (Fin 2 → ℤ) → ℝ
  | ∞, v => v 0
  | (t : ℝ), v => v 0 * t + v 1

/-- A side of a line is where its functional is positive. -/
theorem mem_side_iff {s : OnePoint ℝ} {v : Lattice} : v ∈ side s ↔ 0 < slopeForm s v.toAdd := by
  cases s
  · exact Int.cast_pos.symm
  · exact Iff.rfl

/-- The functional is additive. -/
theorem slopeForm_add (s : OnePoint ℝ) (v w : Fin 2 → ℤ) :
    slopeForm s (v + w) = slopeForm s v + slopeForm s w := by
  cases s
  · exact Int.cast_add _ _
  · show ((v 0 + w 0 : ℤ) : ℝ) * _ + ((v 1 + w 1 : ℤ) : ℝ) = _ + _
    push_cast
    show _ = (v 0 : ℝ) * _ + v 1 + (w 0 * _ + w 1)
    ring

/-- The functional is compatible with signs. -/
theorem slopeForm_neg (s : OnePoint ℝ) (v : Fin 2 → ℤ) : slopeForm s (-v) = -slopeForm s v := by
  have h0 := slopeForm_add s 0 0
  have h := slopeForm_add s v (-v)
  rw [add_zero] at h0
  rw [add_neg_cancel] at h
  linarith

/-- A gluing carries the functional of a slope to a multiple of the functional of the slope to which
it is carried. -/
theorem exists_slopeForm_hom (A : Gluing) (s : OnePoint ℝ) : ∃ c : ℝ, c ≠ 0 ∧
    ∀ v : Lattice, slopeForm s (A.hom v).toAdd = c * slopeForm (A.toGL • s) v.toAdd := by
  have hv (v : Lattice) (i : Fin 2) :
      ((A.hom v).toAdd i : ℝ) = A.1 i 0 * v.toAdd 0 + A.1 i 1 * v.toAdd 1 := by
    fin_cases i <;> simp [Gluing.hom]
  have hA (i j : Fin 2) : A.toGL i j = A.1 j i := rfl
  have hdet : (A.1 0 0 : ℝ) * A.1 1 1 - A.1 0 1 * A.1 1 0 = -1 := by
    have h := A.2
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    simp only [hA]
    split_ifs with h
    · refine ⟨A.1 0 0, fun h0 => by simp [h, h0] at hdet, fun v => (hv v 0).trans ?_⟩
      rw [h, zero_mul, add_zero]
      rfl
    · refine ⟨A.1 0 1, h, fun v => (hv v 0).trans ?_⟩
      show _ = _ * (_ * (_ / _) + _)
      rw [mul_add, mul_left_comm, mul_div_cancel₀ _ h, mul_comm]
  | coe t =>
    rw [OnePoint.smul_some_eq_ite]
    simp only [hA]
    have hf (v : Lattice) : slopeForm t (A.hom v).toAdd =
        (A.1 0 0 * t + A.1 1 0) * v.toAdd 0 + (A.1 0 1 * t + A.1 1 1) * v.toAdd 1 := by
      show _ * _ + _ = _
      rw [hv, hv]
      ring
    split_ifs with h
    · refine ⟨A.1 0 0 * t + A.1 1 0, fun h0 => ?_, fun v => (hf v).trans ?_⟩
      · have h1 : (A.1 0 0 : ℝ) * (A.1 0 1 * t + A.1 1 1) -
            A.1 0 1 * (A.1 0 0 * t + A.1 1 0) = -1 := by linear_combination hdet
        simp [h, h0] at h1
      · rw [h, zero_mul, add_zero]
        rfl
    · refine ⟨A.1 0 1 * t + A.1 1 1, h, fun v => (hf v).trans ?_⟩
      show _ = _ * (_ * (_ / _) + _)
      rw [mul_add, mul_left_comm, mul_div_cancel₀ _ h, mul_comm]

/-- The map of a gluing on the groups of the tori as an isomorphism. -/
def Gluing.equiv (A : Gluing) : Lattice ≃* Lattice where
  toFun := A.hom
  invFun := A.symm.hom
  left_inv v := by
    show Multiplicative.ofAdd ((-A.1.adjugate).mulVec (A.1.mulVec v.toAdd)) = v
    rw [Matrix.mulVec_mulVec, neg_mul, Matrix.adjugate_mul, A.2, neg_one_smul, neg_neg,
      Matrix.one_mulVec]
    rfl
  right_inv v := by
    show Multiplicative.ofAdd (A.1.mulVec ((-A.1.adjugate).mulVec v.toAdd)) = v
    rw [Matrix.mulVec_mulVec, mul_neg, Matrix.mul_adjugate, A.2, neg_one_smul, neg_neg,
      Matrix.one_mulVec]
    rfl
  map_mul' := A.hom.map_mul

/-- A gluing carries the side of a line to a side of the line of the slope to which it is
carried. -/
theorem side_smul (A : Gluing) (s : OnePoint ℝ) :
    A.hom ⁻¹' side s = side (A.toGL • s) ∨ A.hom ⁻¹' side s = (side (A.toGL • s))⁻¹ := by
  obtain ⟨c, hc, h⟩ := exists_slopeForm_hom A s
  rcases hc.lt_or_gt with hc | hc
  · right
    ext v
    rw [Set.mem_preimage, mem_side_iff, h, Set.mem_inv, mem_side_iff, toAdd_inv, slopeForm_neg,
      neg_pos, ← smul_eq_mul, smul_pos_iff_of_neg_left hc]
  · left
    ext v
    rw [Set.mem_preimage, mem_side_iff, h, mem_side_iff, mul_pos_iff_of_pos_left hc]

/-! ### Changes of coordinates -/

section Equiv

variable {C D A B : Type*} [Group C] [Group D] [Group A] [Group B]

/-- The sign of a set is that of the set of the inverses. -/
theorem hasSign_inv {P K : Set A} : HasSign P K⁻¹ ↔ HasSign P K := by
  refine or_comm.trans (or_congr ⟨fun h k hk => ?_, fun h k hk => h hk⟩
    ⟨fun h k hk => h (Set.inv_mem_inv.2 hk), fun h k hk => ?_⟩)
  · rw [← inv_inv k]
    exact h _ (Set.inv_mem_inv.2 hk)
  · rw [← inv_inv k]
    exact h _ hk

/-- An isomorphism carries positive cones to positive cones. -/
theorem isPositiveCone_preimage (e : D ≃* C) {P : Set D} (hP : IsPositiveCone P) :
    IsPositiveCone (e.symm ⁻¹' P) := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun a ha b hb => ?_, ?_, fun a ha ha' => ?_, fun a => ?_⟩
  · rw [Set.mem_preimage, map_mul]
    exact h1 _ ha _ hb
  · rwa [Set.mem_preimage, map_one]
  · rw [Set.mem_preimage, map_inv] at ha'
    exact h3 _ ha ha'
  · rw [Set.mem_preimage, Set.mem_preimage, map_inv]
    exact (h4 (e.symm a)).imp_left fun h => e.symm.injective (h.trans (map_one _).symm)

/-- The extension of left orders is carried over by an isomorphism of the smaller group. -/
theorem ConesExtend.comp_equiv {φ : C →* A} {H : Set C} {𝒩 : Set (Set A)} (h : ConesExtend φ H 𝒩)
    (e : D ≃* C) : ConesExtend (φ.comp e.toMonoidHom) (e ⁻¹' H) 𝒩 := by
  intro P hP hPH
  obtain ⟨Q, hQ, hQ𝒩, hQP⟩ := h _ (isPositiveCone_preimage e hP) (hPH.imp
    (fun h1 c hc => h1 (by rwa [Set.mem_preimage, e.apply_symm_apply])) fun h1 c hc => by
      rw [Set.mem_preimage, map_inv]
      exact h1 _ (by rwa [Set.mem_preimage, e.apply_symm_apply]))
  refine ⟨Q, hQ, hQ𝒩, ?_⟩
  rw [MonoidHom.coe_comp, Set.preimage_comp, hQP]
  ext d
  simp

/-- An isomorphism carries peripheral structures to peripheral structures. -/
theorem IsPeripheral.mulEquiv {𝒩 : Set (Set A)} (h : IsPeripheral 𝒩) (e : A ≃* B) :
    IsPeripheral {K | e ⁻¹' K ∈ 𝒩} where
  conj_mem K hK b := by
    show e ⁻¹' _ ∈ 𝒩
    convert h.conj_mem _ hK (e.symm b) using 1
    ext a
    constructor
    · rintro ⟨x, hx, hxa⟩
      exact ⟨e.symm x, by rwa [Set.mem_preimage, e.apply_symm_apply], e.injective (by simpa)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e x, hx, by simp⟩
  exists_pow K hK k hk l hl := by
    obtain ⟨n, hn⟩ := h.exists_pow _ hK (e.symm k) (by rwa [Set.mem_preimage, e.apply_symm_apply])
      (e.symm l) (by rwa [Set.mem_preimage, e.apply_symm_apply])
    exact ⟨n, by simpa using hn⟩

end Equiv

/-! ### Amalgams of two groups -/

/-- Two groups as a family. -/
def pieces (W S : Type u) : Bool → Type u
  | false => W
  | true => S

instance (W S : Type u) [Group W] [Group S] : ∀ b, Group (pieces W S b)
  | false => inferInstanceAs (Group W)
  | true => inferInstanceAs (Group S)

/-- Two maps as a family. -/
def pieceMap {C : Type*} [Group C] {W S : Type u} [Group W] [Group S] (f : C →* W) (g : C →* S) :
    ∀ b, C →* pieces W S b
  | false => f
  | true => g

/-- An amalgam is the amalgamated product. -/
theorem IsAmalgam.exists_equiv {C : Type} {S T G : Type u} [Group C] [Group S] [Group T] [Group G]
    {f : C →* S} {g : C →* T} {k : S →* G} {l : T →* G} (h : IsAmalgam f g k l) :
    ∃ e : PushoutI (pieceMap f g) ≃* G,
      (∀ x : S, e (PushoutI.of (φ := pieceMap f g) false x) = k x) ∧
        ∀ x : T, e (PushoutI.of (φ := pieceMap f g) true x) = l x := by
  let kl : ∀ b, pieces S T b →* G
    | false => k
    | true => l
  have hkl : ∀ b, (kl b).comp (pieceMap f g b) = k.comp f
    | false => rfl
    | true => h.comp_eq
  let e := PushoutI.lift kl (k.comp f) hkl
  have hk (x : S) : e (PushoutI.of (φ := pieceMap f g) false x) = k x :=
    PushoutI.lift_of kl (k.comp f) hkl (i := false) x
  have hl (x : T) : e (PushoutI.of (φ := pieceMap f g) true x) = l x :=
    PushoutI.lift_of kl (k.comp f) hkl (i := true) x
  have hof : ∀ b, (PushoutI.of (φ := pieceMap f g) b).comp (pieceMap f g b) =
    PushoutI.base (pieceMap f g) := fun b => PushoutI.of_comp_eq_base b
  obtain ⟨e', ⟨h1, h2⟩, -⟩ := h.existsUnique (PushoutI (pieceMap f g))
    (PushoutI.of (φ := pieceMap f g) false) (PushoutI.of (φ := pieceMap f g) true)
    ((hof true).trans (hof false).symm)
  have h1' (x : S) : e' (k x) = PushoutI.of (φ := pieceMap f g) false x := DFunLike.congr_fun h1 x
  have h2' (x : T) : e' (l x) = PushoutI.of (φ := pieceMap f g) true x := DFunLike.congr_fun h2 x
  obtain ⟨u, -, hu⟩ := h.existsUnique G k l h.comp_eq
  refine ⟨e.toMulEquiv e' (PushoutI.hom_ext_nonempty fun b => MonoidHom.ext fun x => ?_)
    ((hu _ ⟨MonoidHom.ext fun x => (congrArg e (h1' x)).trans (hk x),
      MonoidHom.ext fun x => (congrArg e (h2' x)).trans (hl x)⟩).trans
        (hu _ ⟨MonoidHom.id_comp _, MonoidHom.id_comp _⟩).symm), hk, hl⟩
  cases b
  · exact (congrArg e' (hk x)).trans (h1' x)
  · exact (congrArg e' (hl x)).trans (h2' x)

/-- **Left orders of an amalgam along a torus.**  If left orders with given slopes extend from some
tori to `W`, and those of the matching slope from a torus to `S`, then they extend from the tori of
`W` to the amalgam of `W` and `S`. -/
theorem HasExtension.amalgam {ι : Type*} {W S G : Type u} [Group W] [Group S] [Group G]
    {ψ : ι → Lattice →* W} {s : ι → OnePoint ℝ} {𝒩 : Set (Set W)} (hW : HasExtension ψ s 𝒩)
    {i : ι} {A : Gluing} {f : Lattice →* S} {𝒩' : Set (Set S)}
    (hS : HasExtension (fun _ : Unit => f) (fun _ => A.toGL • s i) 𝒩') {k : W →* G} {l : S →* G}
    (h : IsAmalgam ((ψ i).comp A.hom) f k l) : ∃ 𝒩, HasExtension (fun j => k.comp (ψ j)) s 𝒩 := by
  obtain ⟨e, hk, -⟩ := h.exists_equiv
  let N : ∀ b, Set (Set (pieces W S b))
    | false => 𝒩
    | true => 𝒩'
  have hA : Bijective A.hom := A.equiv.bijective
  have hφ : ∀ b, Injective (pieceMap ((ψ i).comp A.hom) f b)
    | false => (hW.injective i).comp hA.1
    | true => hS.injective ()
  have hN : ∀ b, IsPeripheral (N b)
    | false => hW.isPeripheral
    | true => hS.isPeripheral
  have hH : ∀ b, pieceMap ((ψ i).comp A.hom) f b '' side (A.toGL • s i) ∈ N b
    | false => by
      show ψ i ∘ A.hom '' _ ∈ 𝒩
      rw [Set.image_comp]
      rcases side_smul A (s i) with h1 | h1
      · rw [← h1, Set.image_preimage_eq _ hA.2]
        exact hW.mem i
      · rw [← inv_inv (side (A.toGL • s i)), ← h1, Set.image_inv, Set.image_preimage_eq _ hA.2,
          Set.image_inv]
        exact hW.inv_mem i
    | true => hS.mem ()
  have hext : ∀ b, ConesExtend (pieceMap ((ψ i).comp A.hom) f b) (side (A.toGL • s i)) (N b)
    | false => by
      intro P hP hPH
      refine (hW.conesExtend i).comp_equiv A.equiv P hP ?_
      rcases side_smul A (s i) with h1 | h1
      · exact h1 ▸ hPH
      · exact h1 ▸ hasSign_inv.2 hPH
    | true => hS.conesExtend ()
  have hmem {K : Set W} (hK : K ∈ 𝒩) : k '' K ∈
      {K | e ⁻¹' K ∈ amalgamPeripheral (pieceMap ((ψ i).comp A.hom) f) N} := by
    have h1 (x : PushoutI (pieceMap ((ψ i).comp A.hom) f)) : 1 * x * 1⁻¹ = x := by
      rw [one_mul, inv_one, mul_one]
    refine ⟨false, K, hK, 1, Set.ext fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨w, hw, hx⟩
      exact ⟨w, hw, e.injective ((congrArg e (h1 _)).trans ((hk w).trans hx))⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, (hk w).symm.trans (congrArg e (h1 _).symm)⟩
  have hkinj : Injective k := fun x y hxy =>
    PushoutI.of_injective hφ false (e.injective ((hk x).trans (hxy.trans (hk y).symm)))
  refine ⟨{K | e ⁻¹' K ∈ amalgamPeripheral (pieceMap ((ψ i).comp A.hom) f) N},
    (isPeripheral_amalgamPeripheral hN).mulEquiv e, fun j => hkinj.comp (hW.injective j),
    fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [MonoidHom.coe_comp, Set.image_comp]
    exact hmem (hW.mem j)
  · rw [MonoidHom.coe_comp, Set.image_comp, ← Set.image_inv]
    exact hmem (hW.inv_mem j)
  · convert (ConesExtend.pushoutI hφ hN hH hext (i := false) (hW.conesExtend j)).mulEquiv e using 1
    exact MonoidHom.ext fun v => (hk (ψ j v)).symm

/-- There is a left order of the group of a torus with a given slope. -/
theorem exists_isPositiveCone_hasSign_side (s : OnePoint ℝ) :
    ∃ P : Set Lattice, IsPositiveCone P ∧ HasSign P (side s) := by
  have h0 : slopeForm s 0 = 0 := by
    have h := slopeForm_neg s 0
    rw [neg_zero] at h
    linarith
  refine ⟨{v | 0 < slopeForm s v.toAdd ∨ slopeForm s v.toAdd = 0 ∧
    (0 < v.toAdd 0 ∨ v.toAdd 0 = 0 ∧ 0 < v.toAdd 1)}, ⟨fun a ha b hb => ?_, ?_, fun a ha ha' => ?_,
    fun a => ?_⟩, .inl fun v hv => .inl (mem_side_iff.1 hv)⟩
  · have h := slopeForm_add s a.toAdd b.toAdd
    simp only [Set.mem_ofPred_eq, toAdd_mul, Pi.add_apply] at ha hb ⊢
    rw [h]
    rcases ha with ha | ⟨ha, ha'⟩ <;> rcases hb with hb | ⟨hb, hb'⟩
    · exact .inl (by linarith)
    · exact .inl (by linarith)
    · exact .inl (by linarith)
    · exact .inr ⟨by linarith, by omega⟩
  · simp [h0]
  · simp only [Set.mem_ofPred_eq, toAdd_inv, Pi.neg_apply, slopeForm_neg] at ha ha'
    rcases ha with ha | ⟨ha, h1⟩ <;> rcases ha' with ha' | ⟨ha', h2⟩
    · linarith
    · linarith
    · linarith
    · omega
  · simp only [Set.mem_ofPred_eq, toAdd_inv, Pi.neg_apply, slopeForm_neg]
    rcases lt_trichotomy 0 (slopeForm s a.toAdd) with h | h | h
    · exact .inr (.inl (.inl h))
    · by_cases h1 : a = 1
      · exact .inl h1
      have h2 : a.toAdd 0 ≠ 0 ∨ a.toAdd 1 ≠ 0 := by
        by_contra! h3
        exact h1 (funext fun i => by fin_cases i; exacts [h3.1, h3.2])
      rcases lt_trichotomy 0 (a.toAdd 0) with h3 | h3 | h3
      · exact .inr (.inl (.inr ⟨h.symm, .inl h3⟩))
      · rcases lt_trichotomy 0 (a.toAdd 1) with h4 | h4 | h4
        · exact .inr (.inl (.inr ⟨h.symm, .inr ⟨h3.symm, h4⟩⟩))
        · omega
        · exact .inr (.inr (.inr ⟨by linarith, .inr ⟨by omega, by omega⟩⟩))
      · exact .inr (.inr (.inr ⟨by linarith, .inl (by omega)⟩))
    · exact .inr (.inr (.inl (by linarith)))

/-- A group to which left orders of a torus extend is left-orderable. -/
theorem HasExtension.leftOrderable {ι : Type*} {W : Type*} [Group W] {ψ : ι → Lattice →* W}
    {s : ι → OnePoint ℝ} {𝒩 : Set (Set W)} (hW : HasExtension ψ s 𝒩) (i : ι) :
    Nontrivial W ∧ LeftOrderable W := by
  obtain ⟨P, hP, hPs⟩ := exists_isPositiveCone_hasSign_side (s i)
  obtain ⟨Q, ⟨h1, h2, h3, h4⟩, -, -⟩ := hW.conesExtend i P hP hPs
  obtain ⟨lt, hlt, hl, -⟩ := LeftInvariantOrder.exists_of_cone Q h1 fun g => by
    rcases h4 g with rfl | h | h
    · exact .inl ⟨rfl, h2, by rwa [inv_one]⟩
    · exact .inr (.inl ⟨fun h' => h2 (h' ▸ h), h, h3 g h⟩)
    · exact .inr (.inr ⟨fun h' => h2 (by rwa [h', inv_one] at h), fun h' => h3 g h' h, h⟩)
  exact ⟨(hW.injective i).nontrivial, lt, hlt, hl⟩

end FurtherProofs.GraphManifold
