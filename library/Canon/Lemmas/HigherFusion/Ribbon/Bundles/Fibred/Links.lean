import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.LinkedMaps
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.IdentityLinks

/-!
# Extensions whose link maps are constructible bundles

The link maps of an extension of a constructible bundle by one stratum are constructible bundles if
those of the bundle and those of the new stratum are.  The slide of the last direction keeps this
condition.

## Main definitions

* `HigherFusion.FibredBundle.IsLinked b`, `HigherFusion.FibredBundle.TopStratum.IsLinked d`: the
  link maps are constructible bundles.

## Main results

* `HigherFusion.FibredBundle.IsLinked.extend`
* `HigherFusion.FibredBundle.TopStratum.IsLinked.slide`
* `HigherFusion.FibredBundle.TopStratum.IsLinked.lastMap`
-/

open Set

noncomputable section

namespace HigherFusion.FibredBundle

open ParameterSpace (cube line IsSmooth isSmooth_fst isSmooth_snd)
open Region (face lower shrinkCube isSmooth_shrinkCube shrinkCube_mem lower_shrinkCube onFace
  isSmooth_onFace lower_onFace onFace_mem)

variable {P : ParameterSpace} {n : ℕ}

/-- The part over the member `p` of the family of the open face of a cube with the zeros `Z`,
towards the stratum `i`. -/
def openFace (P : ParameterSpace) (i j : ℕ) (p : P.Point) (Z : Set (Fin j)) :
    Set (P.prod (cube j)).Point :=
  {s | s.1 = p ∧ s.2 ∈ face i j ∧ ∀ k, s.2 k = 0 ↔ k ∈ Z}

/-- The link maps of a bundle with given fibres are constructible bundles. -/
def IsLinked {D : Fin (n + 1) → FramedFamily P} (b : FibredBundle D) : Prop :=
  ∀ (i j : Fin (n + 1)) (h : i ≤ j) (p : P.Point) (Z : Set (Fin j)),
    ((D j).part (b.U j)).IsConstructibleMap ((D i).part (b.U i)) (Prod.map id (lower h))
      (openFace P i j p Z) (b.link i j h)

/-- The link maps of a last stratum are constructible bundles. -/
def TopStratum.IsLinked {D : Fin (n + 1) → FramedFamily P} {b : FibredBundle D}
    {E : FramedFamily P} (d : TopStratum b E) : Prop :=
  ∀ (i : Fin (n + 1)) (p : P.Point) (Z : Set (Fin (n + 1))),
    (E.part d.U).IsConstructibleMap ((D i).part (b.U i)) (Prod.map id (lower i.2.le))
      (openFace P i (n + 1) p Z) (d.link i)

/-- This is the condition on the constructible bundle. -/
theorem isLinked_iff {D : Fin (n + 1) → FramedFamily P} (b : FibredBundle D)
    (hD : ∀ j, (D j).IsManifold univ) (hD' : ∀ j, (D j).IsFibreBundle univ) :
    (b.toConstructible hD hD').HasConstructibleLinks ↔ b.IsLinked :=
  Iff.rfl

/-- Constructible maps pull back along smooth maps of the parameters to all maps with the same
values, of families with the same members. -/
theorem _root_.HigherFusion.FramedFamily.IsConstructibleMap.pullOn {Q Q' R R' : ParameterSpace}
    {W : FramedFamily Q} {W' : FramedFamily Q'} {ρ : Q.Point → Q'.Point}
    {σ : R.Point → R'.Point} {C : Set Q.Point} {C' : Set R.Point}
    {f : Q.Points W.dim → Fin W'.dim → ℝ} (H : W.IsConstructibleMap W' ρ C f)
    {q : R.Point → Q.Point} (hq : IsSmooth q) (hC : MapsTo q C' C)
    {S T : Set (R.Points W.dim)} {A : R.Points W.dim → Matrix (Fin 3) (Fin W.dim) ℝ}
    {S' T' : Set (R'.Points W'.dim)} {A' : R'.Points W'.dim → Matrix (Fin 3) (Fin W'.dim) ℝ}
    {f' : R.Points W.dim → Fin W'.dim → ℝ}
    (hS' : ∀ b ∈ C', ∀ y, (y, σ b) ∈ S' ↔ (y, ρ (q b)) ∈ W'.space)
    (hT' : ∀ b ∈ C', ∀ y, (y, σ b) ∈ T' ↔ (y, ρ (q b)) ∈ W'.wall)
    (hS : ∀ w, w.2 ∈ C' → (w ∈ S ↔ (w.1, q w.2) ∈ W.space))
    (hT : ∀ w, w.2 ∈ C' → (w ∈ T ↔ (w.1, q w.2) ∈ W.wall))
    (hW : W.wall ⊆ W.space) (hf : ∀ w ∈ S, w.2 ∈ C' → f' w = f (w.1, q w.2)) :
    FramedFamily.IsConstructibleMap ⟨W.dim, S, T, A⟩ ⟨W'.dim, S', T', A'⟩ σ C' f' := by
  have hG : IsSmooth (P := (cube W'.dim).prod R) (Q := (cube W'.dim).prod Q) (Prod.map id q) :=
    (isSmooth_fst (Q := R)).prodMk (hq.comp isSmooth_snd)
  have h₁ (w : R.Points W.dim) (hw : w.2 ∈ C') (y : Fin W'.dim → ℝ) :
      w ∈ S ∧ f' w = y ↔ (w.1, q w.2) ∈ W.space ∧ f (w.1, q w.2) = y :=
    ⟨fun h => ⟨(hS w hw).1 h.1, (hf w h.1 hw).symm.trans h.2⟩,
      fun h => ⟨(hS w hw).2 h.1, (hf w ((hS w hw).2 h.1) hw).trans h.2⟩⟩
  have h₂ (w : R.Points W.dim) (hw : w.2 ∈ C') (y : Fin W'.dim → ℝ) :
      w ∈ T ∧ f' w = y ↔ (w.1, q w.2) ∈ W.wall ∧ f (w.1, q w.2) = y :=
    have h (h : (w.1, q w.2) ∈ W.wall) := hf w ((hS w hw).2 (hW h)) hw
    ⟨fun h' => ⟨(hT w hw).1 h'.1, (h ((hT w hw).1 h'.1)).symm.trans h'.2⟩,
      fun h' => ⟨(hT w hw).2 h'.1, (h h'.1).trans h'.2⟩⟩
  exact ⟨H.1.pullOn hG (fun z hz => ⟨(hT' _ hz.2 _).1 hz.1, hC hz.2⟩)
    (fun w hw => h₁ (w.1, w.2.2) hw.2 w.2.1) fun w hw => h₂ (w.1, w.2.2) hw.2 w.2.1,
    H.2.pullOn hG (fun z hz => ⟨⟨(hS' _ hz.2 _).1 hz.1.1, fun h => hz.1.2 ((hT' _ hz.2 _).2 h)⟩,
      hC hz.2⟩) (fun w hw => h₁ (w.1, w.2.2) hw.2 w.2.1) fun w hw => h₂ (w.1, w.2.2) hw.2 w.2.1⟩

/-- Constructible maps restrict to parts of the parameters. -/
theorem _root_.HigherFusion.FramedFamily.IsConstructibleMap.restrict {Q Q' : ParameterSpace}
    {W : FramedFamily Q} {W' : FramedFamily Q'} {ρ : Q.Point → Q'.Point} {C C' : Set Q.Point}
    {f : Q.Points W.dim → Fin W'.dim → ℝ} (H : W.IsConstructibleMap W' ρ C f) (h : C' ⊆ C)
    (hW : W.wall ⊆ W.space) :
    W.IsConstructibleMap W' ρ C' ({w ∈ W.space | w.2 ∈ C'}.indicator f) :=
  H.pullOn (q := id) Q.contDiff_vec_retract h (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) hW fun _ hw hw' =>
      indicator_of_mem (s := {w ∈ W.space | w.2 ∈ C'}) ⟨hw, hw'⟩ _

/-- Constructible maps of equal parts of products with cubes. -/
theorem _root_.HigherFusion.FramedFamily.IsConstructibleMap.partCongr {W W' : FramedFamily P}
    {i j : ℕ} {S S₁ : Set ((P.prod (cube j)).Points W.dim)}
    {T T₁ : Set ((P.prod (cube i)).Points W'.dim)}
    {ρ : (P.prod (cube j)).Point → (P.prod (cube i)).Point} {C : Set (P.prod (cube j)).Point}
    {f f₁ : (P.prod (cube j)).Points W.dim → Fin W'.dim → ℝ}
    (H : (W.part S).IsConstructibleMap (W'.part T) ρ C f) (hS : S₁ = S) (hT : T₁ = T)
    (hf : f₁ = f) : (W.part S₁).IsConstructibleMap (W'.part T₁) ρ C f₁ := by
  subst hS hT hf
  exact H

section Extend

variable {D : Fin (n + 1 + 1) → FramedFamily P}

/-- The link maps of the last face. -/
theorem IsLinked.init {b : FibredBundle D} (h : b.IsLinked) : b.init.IsLinked :=
  fun i j => h i.castSucc j.castSucc

/-- The link maps of the last stratum. -/
theorem IsLinked.top {b : FibredBundle D} (h : b.IsLinked) : b.top.IsLinked :=
  fun i => h i.castSucc (Fin.last _) (Fin.le_last _)

/-- The link maps of an extension are constructible bundles if those of the bundle and those of the
new stratum are. -/
theorem IsLinked.extend {b : FibredBundle fun j : Fin (n + 1) => D j.castSucc}
    {d : TopStratum b (D (Fin.last _))} (hb : b.IsLinked) (hd : d.IsLinked) :
    (FibredBundle.extend b d).IsLinked := by
  intro i j hij p Z
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last =>
      exact FramedFamily.isConstructibleMap_of_eq ((FibredBundle.extend b d).wall_subset _)
        fun w hw => ((FibredBundle.extend b d).refl _ w hw.2).1
    | cast i =>
      exact (hd i p Z).partCongr (extendSet_last b d) (extendSet_castSucc b d i)
        (link_extend_last b d i).1
  | cast j =>
    obtain ⟨i, rfl⟩ : ∃ i' : Fin (n + 1), i'.castSucc = i :=
      ⟨⟨i, (Fin.le_def.1 hij).trans_lt j.2⟩, rfl⟩
    exact (hb i j hij p Z).partCongr (extendSet_castSucc b d j) (extendSet_castSucc b d i)
      (congrArg (fun c => c.link i j hij) (init_extend b d))

end Extend

/-- **The slide of the last direction keeps the condition on the link maps.** -/
theorem TopStratum.IsLinked.slide {D : Fin (n + 1) → FramedFamily P} {b : FibredBundle D}
    {E : FramedFamily P} {d : TopStratum b E} (h : d.IsLinked) {κ : P.Point → ℝ}
    (hκ : IsSmooth (Q := line) κ) (h' : ∀ s, κ s ∈ Icc 0 1) : (d.slide hκ h').IsLinked := by
  intro i p Z
  have hZ : MapsTo (shrinkCube κ) (openFace P i (n + 1) p Z)
      (openFace P i (n + 1) p {k | k ∈ Z ∨ k = Fin.last n ∧ κ p = 1}) := fun s hs => by
    refine ⟨hs.1, shrinkCube_mem h' hs.2.1, fun k => ?_⟩
    rw [mem_ofPred_eq, ← hs.2.2 k, ← hs.1]
    dsimp only [shrinkCube]
    split_ifs with hk
    · rw [mul_eq_zero, sub_eq_zero, or_comm, eq_comm (a := 1)]
      exact or_congr_right (and_iff_right hk).symm
    · exact (or_iff_left fun h => hk h.1).symm
  have e (T : Set ((P.prod (cube i)).Points (D i).dim)) (s : (P.prod (cube (n + 1))).Point) (y) :
      (y, Prod.map id (lower i.2.le) s) ∈ T ↔
        (y, Prod.map id (lower i.2.le) (shrinkCube κ s)) ∈ T :=
    iff_of_eq (congrArg (fun u => (y, s.1, u) ∈ T)
      (lower_shrinkCube κ (Nat.lt_succ_iff.1 i.2) s).symm)
  exact (h i p _).pullOn (isSmooth_shrinkCube hκ) hZ (fun s _ => e _ s) (fun s _ => e _ s)
    (fun x hx => and_congr_right fun _ => d.mem_slide hκ h' hx.2.1)
    (fun x hx => and_congr_right fun _ => d.mem_slide hκ h' hx.2.1) d.wall_subset
    fun x hx hx' => (d.slideLink_of_mem ((d.mem_slide hκ h' hx'.2.1).1 hx.2) hx'.2.1).1

variable {D : Fin (n + 1) → FramedFamily P} {b : FibredBundle D} {E : FramedFamily P}

/-- The link map of the last stratum to the one before is a constructible bundle. -/
theorem TopStratum.IsLinked.lastMap {d : TopStratum b E} (h : d.IsLinked) :
    IsConstructibleMap d.lastMap := by
  intro p Z
  have hZ : MapsTo onFace (openFace P n n p Z)
      (openFace P n (n + 1) p {k | ∀ h : (k : ℕ) < n, ⟨k, h⟩ ∈ Z}) := fun s hs => by
    refine ⟨hs.1, onFace_mem.2 hs.2.1, fun k => ?_⟩
    dsimp only [onFace, mem_ofPred_eq]
    split_ifs with hk
    · exact (hs.2.2 _).trans ⟨fun h _ => h, fun h => h hk⟩
    · exact iff_of_true rfl fun h => absurd h hk
  have e (T : Set ((P.prod (cube n)).Points (D (Fin.last n)).dim)) (s : (P.prod (cube n)).Point)
      (y) : (y, s) ∈ T ↔ (y, Prod.map id (lower n.le_succ) (onFace s)) ∈ T :=
    iff_of_eq (congrArg (fun u => (y, s.1, u) ∈ T) (lower_onFace s).symm)
  exact (h (Fin.last n) p _).pullOn (σ := id) isSmooth_onFace hZ (fun s _ => e _ s)
    (fun s _ => e _ s) (fun x hx => Iff.rfl) (fun x hx => Iff.rfl) d.wall_subset
      fun x hx hx' => rfl

end HigherFusion.FibredBundle

end
