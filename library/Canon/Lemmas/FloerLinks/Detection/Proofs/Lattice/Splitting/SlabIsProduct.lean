/-
The slab of a fine sampling consists of products.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Extend
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.RegionHeight
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.SlabPiece
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.SlabWindowHolds

/-!
# The slab consists of products

At a small overlap the sheet of an insertable piece is read in space by the placed map on the
rounded region.  There the height of the slab has the facts of the window, so each region of the
slab is a product relative to its signs.

## Main results

* `FloerLinks.Lattice.slabIsProduct`
-/

noncomputable section

open Set Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- **In fine samplings the slab consists of products relative to the signs.** -/
theorem slabIsProduct : SlabIsProduct := by
  intro P φ ε N κ₀ L c₀ e g hi
  have hN := hi.pos
  have hac := hi.regular.acute
  obtain ⟨r, γ, hγ, hbound⟩ := hi.placed.bounded
  obtain ⟨ν, hν, hsmall⟩ := hi.placed.small
  have hwidth : HoldsForFineSamplings N L c₀ g fun M R δ l =>
      IsGoodSampling N M L c₀ g R δ l ∧ 0 < δ ∧ δ < γ / 9 ∧ δ < 1 / 8 :=
    ⟨0, fun R _ => ⟨min (γ / 9) (1 / 8), lt_min (by linarith) (by norm_num), fun δ hδ =>
      ⟨1, one_pos, fun _ _ => ⟨0, fun _ _ _ _ _ hl => ⟨hl, hδ.1,
        hδ.2.trans_le (min_le_left _ _), hδ.2.trans_le (min_le_right _ _)⟩⟩⟩⟩⟩
  refine ((slabWindowsHold P φ ε N κ₀ L c₀ e g hi).and hwidth).mono ?_
  rintro M R δ l ⟨hwin, hl, hδ, hδγ, hδ₁⟩ c hc
  have hM := hl.pos
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  set L' := L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)
  have hac' : ∀ w, IsAcuteAt L'.sheets w := (hl.isRegular hi.regular).acute
  -- the overlap
  set κ := min 1 (ν * M)
  have hκ : 0 < κ := lt_min one_pos (mul_pos hν hM')
  have hκ₁ : κ ≤ 1 := min_le_left _ _
  have hκ' : 0 < κ / M := div_pos hκ hM'
  have hκ'₁ : κ / M ≤ 1 := (div_le_self hκ.le (by exact_mod_cast hM)).trans hκ₁
  obtain ⟨e', Φ, hmodel, hΦ, -, -, hread⟩ :=
    hsmall (κ / M) ⟨hκ', (div_le_iff₀ hM').2 (min_le_right _ _)⟩
  set H := roundedHeight N (κ / M) L.sheets c₀
  have hside : e' '' P.side = {x | 0 ≤ H x} :=
    hmodel.side.trans (setOf_roundedHeight_nonneg hκ' hκ'₁ hac).symm
  have hmem : ∀ y, 0 ≤ H (Canon.toSphereThree y) → y ∈ openRegion N L.sheets c₀ := fun y hy =>
    (roundedHeight_local hM hκ hκ₁ hac hy).1
  have hfar : ∀ y, 0 ≤ H (Canon.toSphereThree y) → r < ‖y‖ → 9 * δ ≤ ‖g y - 1‖ :=
    fun y hy hr => (by linarith : 9 * δ ≤ γ).trans (hbound y (hmem y hy) hr)
  have heq : ∀ y, 0 ≤ H (Canon.toSphereThree y) →
      Φ 1 (e'.symm (Canon.toSphereThree y)) = g y := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := hside.ge (show Canon.toSphereThree y ∈ {x | 0 ≤ H x} from hy)
    rw [← hxy, e'.symm_apply_apply]
    exact (hread x hx y hxy.symm).symm
  -- the height of the slab
  obtain ⟨u, hu, hform, hnorth, hu0, -, hcomp⟩ := exists_regionHeight (Nat.mul_pos hN hM) hκ hκ₁
    hac' L'.squares.finite_toSet
    (Layout.isRegion_slab (L := L) (M := M) (slab := slabCubes N M L c₀ g R δ l)
      (above := sheetAbove N M g l))
  have hwindow := hwin κ ⟨hκ, hκ₁⟩ e' hmodel u hform
  have hpole : H SphereThree.northPole ≠ 0 := by
    classical
    rw [show H SphereThree.northPole = _ from roundedHeight_northPole]
    split_ifs <;> norm_num
  have hupole : u SphereThree.northPole < 0 := by
    rcases hnorth with h | h
    · rw [h]; norm_num
    exfalso
    obtain ⟨y, hy, hr⟩ := (Canon.tendsto_toSphereThree_cocompact.eventually
      ((isOpen_lt continuous_const hu.continuous).mem_nhds
        (show 0 < u SphereThree.northPole by rw [h]; norm_num))).and
      ((tendsto_norm_cocompact_atTop (E := Space)).eventually (eventually_gt_atTop r)) |>.exists
    obtain ⟨hH, hre, him, -⟩ := hwindow.slab y (le_of_lt hy)
    have h₁ := hfar y hH hr
    have h₂ := norm_sub_one_le_of_im (hi.placed.norm_eq_one y (hmem y hH)) hre.le him
    linarith
  obtain ⟨x₀, hx₀, hround, hedge, -⟩ := hcomp c hc
  exact ⟨κ, hκ, hκ₁, isProductAt_of_slabWindow hi.filled
    (hΦ.isSheet 1 (right_mem_Icc.2 zero_le_one)) e'
    (contMDiff_roundedHeight hN hκ' hκ'₁ hac L.squares.finite_toSet)
    (fun _ hx => mfderiv_roundedHeight_ne_zero hN hκ' hκ'₁ hac L.squares.finite_toSet hx)
    hside hpole hδ (by linarith) (isOpen_openRegion hac) hmem hi.placed.contDiffOn heq ⟨r, hfar⟩
    hu hu0 hupole hwindow hx₀ hround hedge⟩

end FloerLinks.Lattice

end
