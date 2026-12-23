import Canon.Lemmas.FloerLinks.Webster.BraidingBlack
import Canon.Lemmas.FloerLinks.Webster.RedStrandDescent
import Canon.Lemmas.KLR.TensorProductFinite

/-!
# Two crossings of four red strands split into the products of one crossing each

For two crossings of red strands that share no strand, the product `B_σ × B_τ → B_(τσ)` has a
spanning image: in a diagram with the crossing of `τ` over that of `σ` the black strands between
the two can be pushed out until the crossings are next to each other and exchange their heights.

The black strands between the crossings are read in the quiver Hecke algebra on all strands and
treated by induction on the number of their crossings. A reduced word either ends, at the top or
at the bottom, with a crossing that slides through the red crossing there, or with two crossings
of one black strand with the two red strands of the lower crossing, which slide through it
together.

## Main results

* `FloerLinks.Webster.braidingProduct_eq_top`: the products span `B_(τσ)`.
-/

universe u v

open MulOpposite

open Garside.Perm (invCount)

namespace FloerLinks.Webster

open KLR KLR.WStendhalDiagram
open KLR.StendhalTriple (allLabels)
open KLRAlgebra (lo hi tau tauWord wordPerm)
open StendhalAlgebra (Gen genTop genBottom)

variable {I : Type u} {k : Type v} [CommRing k] {l : ℕ} {lam : Fin l → I → ℕ}
  {ν : Multiset I} (Q : I → I → MvPolynomial (Fin 2) k)

/-- The transposition of the red strands in the places `m` and `m + 1`. -/
abbrev redSwap (m : Fin (l - 1)) : Equiv.Perm (Fin l) := Equiv.swap (lo m) (hi m)

/-- A transposition of neighbours has one inversion. -/
theorem inversions_redSwap (a : Fin (l - 1)) : inversions (redSwap a) = 1 := by
  rw [inversions, Finset.card_eq_one]
  refine ⟨(lo a, hi a), Finset.ext fun ⟨x, y⟩ => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq,
    Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff, KLRAlgebra.lo_val, KLRAlgebra.hi_val]
  split_ifs <;> simp [KLRAlgebra.lo_val, KLRAlgebra.hi_val] at * <;> omega

/-- The inversions of two transpositions of four strands add up. -/
theorem inversions_redSwap_mul {a b : Fin (l - 1)} (hfar : (a : ℕ) + 2 ≤ b ∨ (b : ℕ) + 2 ≤ a) :
    inversions (redSwap b * redSwap a) = inversions (redSwap a) + inversions (redSwap b) := by
  have hne : (lo a, hi a) ≠ (lo b, hi b) := fun e => by
    have := congrArg (fun x : Fin l × Fin l => (x.1 : ℕ)) e
    simp only [KLRAlgebra.lo_val] at this
    omega
  rw [inversions_redSwap, inversions_redSwap, inversions, Finset.card_eq_two]
  refine ⟨_, _, hne, Finset.ext fun ⟨x, y⟩ => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.lt_def,
    Fin.ext_iff, KLRAlgebra.lo_val, KLRAlgebra.hi_val]
  split_ifs <;> simp [KLRAlgebra.lo_val, KLRAlgebra.hi_val] at * <;> omega

/-- Two transpositions whose product is that of two transpositions of four strands are these. -/
theorem eq_of_redSwap_mul_eq {a b m m' : Fin (l - 1)}
    (hfar : (a : ℕ) + 2 ≤ b ∨ (b : ℕ) + 2 ≤ a)
    (h : redSwap m * redSwap m' = redSwap a * redSwap b) :
    m = a ∧ m' = b ∨ m = b ∧ m' = a := by
  have key : ∀ c : Fin (l - 1), (redSwap a * redSwap b) (lo c) = hi c → m = c ∨ m' = c := by
    intro c hc
    rw [← h, Equiv.Perm.mul_apply] at hc
    simp only [redSwap, Equiv.swap_apply_def, Fin.ext_iff, KLRAlgebra.lo_val,
      KLRAlgebra.hi_val] at hc
    split_ifs at hc <;> simp only [KLRAlgebra.lo_val, KLRAlgebra.hi_val] at * <;>
      simp only [Fin.ext_iff] <;> omega
  have ha : (redSwap a * redSwap b) (lo a) = hi a := by
    rw [Equiv.Perm.mul_apply, redSwap, redSwap,
      Equiv.swap_apply_of_ne_of_ne (a := lo b) (b := hi b) (x := lo a), Equiv.swap_apply_left] <;>
      simp only [ne_eq, Fin.ext_iff, KLRAlgebra.lo_val, KLRAlgebra.hi_val] <;> omega
  have hb : (redSwap a * redSwap b) (lo b) = hi b := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne] <;>
      simp only [ne_eq, Fin.ext_iff, KLRAlgebra.lo_val, KLRAlgebra.hi_val] <;> omega
  have hab : a ≠ b := fun e => by have := congrArg Fin.val e; omega
  rcases key a ha with rfl | rfl <;> rcases key b hb with rfl | rfl
  · exact absurd rfl hab
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hab

/-- A list put under a list put under lists. -/
theorem underRaw_underRaw (a c e : StendhalTriple lam ν) (D D' : List (Piece lam ν))
    (y : Raw lam ν →₀ k) :
    underRaw a c D' (underRaw c e D y) = underRaw a e (D ++ D') y := by
  classical
  refine LinearMap.congr_fun (raw_ext (f := underRaw a c D' ∘ₗ underRaw c e D)
    (g := underRaw a e (D ++ D')) fun ⟨b, F, t⟩ => ?_) y
  simp only [LinearMap.comp_apply, underRaw_single]
  split_ifs with hb
  · simp [underRaw_single]
  · rw [map_zero]

variable {w : Equiv.Perm (Fin l)} (b : Fin (l - 1)) (t : StendhalTriple lam ν)

/-- An element of `T̃` between the crossing of the red strands in the places `b` and `b + 1`,
with top `t`, and lists of pieces: the class of the resulting diagrams. -/
noncomputable def middleClass (z : Raw lam ν →₀ k) :
    StendhalAlgebra Q (lam ∘ ⇑(redSwap b)) ν →ₗ[k] BraidingBimodule Q lam w ν :=
  (Submodule.liftQ (contextKer lam ν Q w (redSwap b))
      (braidingClass Q lam w ν ∘ₗ toSpan w ∘ₗ prepend [redCross b t] t) fun y hy => by
    simp only [contextKer, Submodule.mem_iInf, Submodule.mem_comap] at hy
    exact LinearMap.mem_ker.2 (LinearMap.mem_ker.1 (le_ker_braidingClass Q
      (Submodule.mem_sup_left
        (hy ⟨[redCross b t], by simp [redPerm, redCross, Piece.redPerm]⟩ t))))) ∘ₗ
    LinearMap.applyₗ (Submodule.Quotient.mk z) ∘ₗ (contextAction Q w (redSwap b)).toLinearMap

/-- The value on a word. -/
theorem middleClass_mk (z : Raw lam ν →₀ k)
    (P : FreeAlgebra k (Gen (lam ∘ ⇑(redSwap b)) ν)) :
    middleClass Q (w := w) b t z (StendhalAlgebra.mk Q _ P) =
      braidingClass Q lam w ν (toSpan w (prepend [redCross b t] t (rawWord P z))) := by
  simp only [middleClass, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.applyₗ_apply_apply]
  unfold contextAction StendhalAlgebra.mk
  erw [RingQuot.liftAlgHom_mkAlgHom_apply]
  rfl

section Middle

variable {a b : Fin (l - 1)} {t : StendhalTriple lam ν}
  (hlen : inversions (redSwap b * redSwap a) = inversions (redSwap a) + inversions (redSwap b))

/-- The list with the crossing of the red strands in the places `a` and `a + 1` alone. -/
noncomputable abbrev bottomRaw (a : Fin (l - 1)) (u : StendhalTriple lam ν) : Raw lam ν →₀ k :=
  Finsupp.single (u, [redCross a u], u) 1

variable {Q} {x : StendhalAlgebra Q (lam ∘ ⇑(redSwap b)) ν}

/-- Black pieces at the bottom that slide through the lower crossing as a whole. -/
theorem middleClass_mul_mem_of_slide {u u2 : StendhalTriple lam ν}
    (ih : middleClass Q b t (bottomRaw a u2) x ∈ braidingProduct lam ν Q hlen)
    (D : List (StendhalDiagram.Piece lam ν)) (hD : IsStack (D.map Sum.inl) u u2)
    (he : ∀ y : Raw lam ν →₀ k,
      braidingClass Q lam (redSwap b * redSwap a) ν (toSpan _
          (underRaw u u2 (D.map Sum.inl ++ [redCross a u]) y)) =
        braidingClass Q lam (redSwap b * redSwap a) ν (toSpan _
          (underRaw u u2 ([redCross a u2] ++ D.map Sum.inl) y)))
    {P' : FreeAlgebra k (Gen (lam ∘ ⇑(redSwap b)) ν)}
    (hP' : rawWord P' (bottomRaw a u : Raw lam ν →₀ k) =
      Finsupp.single (u, D.map Sum.inl ++ [redCross a u], u2) 1) :
    middleClass Q b t (bottomRaw a u) (x * StendhalAlgebra.mk Q _ P') ∈
      braidingProduct lam ν Q hlen := by
  classical
  obtain ⟨P, rfl⟩ : ∃ P, StendhalAlgebra.mk Q _ P = x := RingQuot.mkAlgHom_surjective k _ x
  rw [middleClass_mk] at ih
  rw [← map_mul, middleClass_mk, map_mul, Module.End.mul_apply, hP',
    show (Finsupp.single (u, D.map Sum.inl ++ [redCross a u], u2) 1 : Raw lam ν →₀ k) =
      underRaw u u2 (D.map Sum.inl ++ [redCross a u]) (Finsupp.single (u2, [], u2) 1) by
      rw [underRaw_single, if_pos rfl, List.nil_append],
    ← underRaw_rawWord, ← underRaw_prepend, he, ← underRaw_underRaw u u2 u2]
  refine braidingClass_underRaw_mem (fun c y hy => op_smul_mem_braidingProduct hlen c hy) D hD ?_
  rwa [underRaw_prepend, underRaw_rawWord, underRaw_single, if_pos rfl, List.nil_append]

/-- A generating diagram at the bottom that keeps the places of the lower crossing. -/
theorem middleClass_mul_gen_mem (ih : ∀ u : StendhalTriple lam ν,
      u.kappa (lo a) = u.kappa (hi a) →
      middleClass Q b t (bottomRaw a u) x ∈ braidingProduct lam ν Q hlen)
    {u : StendhalTriple lam ν} (hu : u.kappa (lo a) = u.kappa (hi a))
    (g : Gen (lam ∘ ⇑(redSwap b)) ν) (hlo : (genBottom g).kappa (lo a) = (genTop g).kappa (lo a))
    (hhi : (genBottom g).kappa (hi a) = (genTop g).kappa (hi a)) :
    middleClass Q b t (bottomRaw a u) (x * StendhalAlgebra.mk Q _ (FreeAlgebra.ι k g)) ∈
      braidingProduct lam ν Q hlen := by
  classical
  obtain ⟨P, rfl⟩ : ∃ P, StendhalAlgebra.mk Q _ P = x := RingQuot.mkAlgHom_surjective k _ x
  by_cases hg : u = (genBottom g).relabel lam
  swap
  · rw [← map_mul, middleClass_mk, map_mul, Module.End.mul_apply, rawWord,
      FreeAlgebra.lift_ι_apply, rawGen, Finsupp.linearCombination_single, one_smul, if_neg hg,
      map_zero, map_zero, map_zero, map_zero]
    exact zero_mem _
  subst hg
  have htop : ((genTop g).relabel lam).kappa (lo a) = ((genTop g).relabel lam).kappa (hi a) :=
    hlo.symm.trans (hu.trans hhi)
  refine middleClass_mul_mem_of_slide hlen (ih _ htop) (genPieces lam g)
    (isStack_genPieces lam g) (fun y => ?_) ?_
  · rcases genPieces_cases lam g with ⟨hp, he⟩ | ⟨p, hp, hv, ht, hb⟩
    · rw [hp, he]
      rfl
    · have hu' : (redCross a p.bottom).IsValid := hb ▸ (show (redCross a _).IsValid from hu)
      have htop' : (redCross a p.top).IsValid := ht ▸ (show (redCross a _).IsValid from htop)
      have hlo' : p.bottom.kappa (lo a) = p.top.kappa (lo a) := ht ▸ hb ▸ hlo
      have hhi' : p.bottom.kappa (hi a) = p.top.kappa (hi a) := ht ▸ hb ▸ hhi
      rw [hp, ht, hb]
      refine congrArg _ (toSpan_underRaw_exchange ?_ ?_ ?_ ?_ ?_ y).symm
      · exact IsStack.append (D := [redCross a _]) ⟨htop', rfl, rfl⟩
          (show IsStack [Sum.inl p] p.bottom p.top from ⟨hv, rfl, rfl⟩)
      · exact IsStack.append (D := [Sum.inl p]) ⟨hv, rfl, rfl⟩
          (show IsStack [redCross a p.bottom] p.bottom p.bottom from ⟨hu', rfl, rfl⟩)
      · simp [redPerm, Piece.redPerm, redCross]
      · simp [Piece.redCount, redCross]
      · exact ⟨[], [], _, _, exchange_redCross a hv hlo' hhi', rfl, rfl⟩
  · simp [rawWord, rawGen, bottomRaw, Finsupp.linearCombination_single]

/-- A generating diagram at the top that keeps the places of the upper crossing. -/
theorem middleClass_gen_mul_mem {z : Raw lam ν →₀ k}
    (ih : ∀ t' : StendhalTriple lam ν, t'.kappa (lo b) = t'.kappa (hi b) →
      middleClass Q b t' z x ∈ braidingProduct lam ν Q hlen)
    (ht : t.kappa (lo b) = t.kappa (hi b)) (g : Gen (lam ∘ ⇑(redSwap b)) ν)
    (hlo : (genBottom g).kappa (lo b) = (genTop g).kappa (lo b))
    (hhi : (genBottom g).kappa (hi b) = (genTop g).kappa (hi b)) :
    middleClass Q b t z (StendhalAlgebra.mk Q _ (FreeAlgebra.ι k g) * x) ∈
      braidingProduct lam ν Q hlen := by
  classical
  obtain ⟨P, rfl⟩ : ∃ P, StendhalAlgebra.mk Q _ P = x := RingQuot.mkAlgHom_surjective k _ x
  rw [← map_mul, middleClass_mk, map_mul, Module.End.mul_apply]
  conv => arg 2; arg 2; arg 2; arg 2; arg 1; rw [rawWord, FreeAlgebra.lift_ι_apply]
  rw [prepend_rawGen]
  split_ifs with hs
  swap
  · rw [map_zero, map_zero]; exact zero_mem _
  obtain rfl : (genTop g).relabel lam = t := hs.2.2
  have hbot : ((genBottom g).relabel lam).kappa (lo b) =
      ((genBottom g).relabel lam).kappa (hi b) := hlo.trans (ht.trans hhi.symm)
  have hX : IsStack [redCross b ((genBottom g).relabel lam)] ((genBottom g).relabel lam)
      ((genBottom g).relabel lam) := ⟨hbot, rfl, rfl⟩
  have key : toSpan (redSwap b * redSwap a) (prepend
      ([redCross b ((genTop g).relabel lam)] ++ (genPieces lam g).map Sum.inl)
        ((genTop g).relabel lam) (rawWord P z)) =
      toSpan (redSwap b * redSwap a) (prepend ((genPieces lam g).map Sum.inl ++
        [redCross b ((genBottom g).relabel lam)]) ((genTop g).relabel lam) (rawWord P z)) := by
    rcases genPieces_cases lam g with ⟨hp, he⟩ | ⟨p, hp, hv, htp, hbp⟩
    · rw [hp, he]
      rfl
    · have hb' : (redCross b p.bottom).IsValid := hbp ▸ (show (redCross b _).IsValid from hbot)
      have ht' : (redCross b p.top).IsValid := htp ▸ (show (redCross b _).IsValid from ht)
      have hlo' : p.bottom.kappa (lo b) = p.top.kappa (lo b) := htp ▸ hbp ▸ hlo
      have hhi' : p.bottom.kappa (hi b) = p.top.kappa (hi b) := htp ▸ hbp ▸ hhi
      rw [hp, htp, hbp]
      refine toSpan_prepend_exchange (a := p.bottom) ?_ ?_ ?_ ?_ ?_ _
      · exact IsStack.append (D := [redCross b _]) ⟨ht', rfl, rfl⟩
          (show IsStack [Sum.inl p] p.bottom p.top from ⟨hv, rfl, rfl⟩)
      · exact IsStack.append (D := [Sum.inl p]) ⟨hv, rfl, rfl⟩
          (show IsStack [redCross b p.bottom] p.bottom p.bottom from ⟨hb', rfl, rfl⟩)
      · simp [redPerm, Piece.redPerm, redCross]
      · simp [Piece.redCount, redCross]
      · exact ⟨[], [], _, _, exchange_redCross b hv hlo' hhi', rfl, rfl⟩
  rw [key]
  have e := prepend_prepend (k := k) ((genPieces lam g).map Sum.inl)
    [redCross b ((genBottom g).relabel lam)] ((genTop g).relabel lam) ((genBottom g).relabel lam)
    (rawWord P z)
  rw [if_pos (isStack_genPieces lam g)] at e
  rw [← e]
  refine braidingClass_prepend_mem (fun c y hy => smul_mem_braidingProduct hlen c hy) _
    (isStack_genPieces lam g) ?_
  rw [← middleClass_mk]
  exact ih _ hbot

/-- Products under the idempotent of the upper end change nothing. -/
theorem middleClass_idem_mul (ht : t.kappa (lo b) = t.kappa (hi b)) (z : Raw lam ν →₀ k) :
    middleClass Q (w := w) b t z (StendhalAlgebra.idem Q _ (t.relabel _) * x) =
      middleClass Q b t z x := by
  classical
  obtain ⟨P, rfl⟩ : ∃ P, StendhalAlgebra.mk Q _ P = x := RingQuot.mkAlgHom_surjective k _ x
  rw [StendhalAlgebra.idem, ← map_mul, middleClass_mk, middleClass_mk, map_mul,
    Module.End.mul_apply]
  congr 2
  rw [StendhalAlgebra.idemF]
  conv_lhs => arg 2; arg 1; rw [rawWord, FreeAlgebra.lift_ι_apply]
  rw [prepend_rawGen]
  exact if_pos ⟨ht, rfl, rfl⟩

/-- Products over the idempotent of the lower end change nothing. -/
theorem middleClass_mul_idem (u : StendhalTriple lam ν) :
    middleClass Q (w := w) b t (bottomRaw a u) (x * StendhalAlgebra.idem Q _ (u.relabel _)) =
      middleClass Q b t (bottomRaw a u) x := by
  classical
  obtain ⟨P, rfl⟩ : ∃ P, StendhalAlgebra.mk Q _ P = x := RingQuot.mkAlgHom_surjective k _ x
  rw [StendhalAlgebra.idem, ← map_mul, middleClass_mk, middleClass_mk, map_mul,
    Module.End.mul_apply]
  congr 4
  rw [StendhalAlgebra.idemF, rawWord, FreeAlgebra.lift_ι_apply, rawGen_idem]
  simp [prepend, IsStack, bottomRaw, Finsupp.linearCombination_single]

/-- Two crossings next to each other are products. -/
theorem middleClass_one_mem (hfar : (a : ℕ) + 2 ≤ b ∨ (b : ℕ) + 2 ≤ a)
    {u : StendhalTriple lam ν} (ht : t.kappa (lo b) = t.kappa (hi b))
    (hu : u.kappa (lo a) = u.kappa (hi a)) :
    middleClass Q b t (bottomRaw a u) 1 ∈ braidingProduct lam ν Q hlen := by
  classical
  rw [← map_one (StendhalAlgebra.mk Q _), middleClass_mk, map_one, Module.End.one_apply]
  simp only [bottomRaw, prepend, Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  swap
  · simp
  obtain rfl : u = t := h.2.2
  have he : Exchange [redCross a u, redCross b u] [redCross b u, redCross a u] := by
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, u, ?_, ?_, ?_, rfl, rfl⟩)))) <;>
      simp only [ne_eq, Fin.ext_iff, KLRAlgebra.lo_val, KLRAlgebra.hi_val] <;> omega
  have hA : IsStack [redCross a u] u u := ⟨hu, rfl, rfl⟩
  have hB : IsStack [redCross b u] u u := ⟨ht, rfl, rfl⟩
  rw [← toSpan_slide (D := [redCross a u] ++ [redCross b u]) (hA.append hB) (hB.append hA)
    (isReducedFor_congr ?_ ?_) ⟨[], [], _, _, he, rfl, rfl⟩]
  · refine braidingClass_append_mem hlen hA ⟨?_, ?_⟩
    · simp [redPerm, redCross, Piece.redPerm]
    · simp [redCross, Piece.redCount, inversions_redSwap]
  · have e : redSwap a * redSwap b = redSwap b * redSwap a := Equiv.ext fun y => by
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs <;> simp [Fin.ext_iff, KLRAlgebra.lo_val, KLRAlgebra.hi_val] at * <;> omega
    simpa [redPerm, redCross, Piece.redPerm] using e
  · simp [redCross, Piece.redCount]

/-- A black strand that crosses both red strands of the lower crossing towards the right. -/
theorem middleClass_mul_downF_downF_mem
    {u : StendhalTriple lam ν} {r r2 : StendhalTriple (lam ∘ ⇑(redSwap b)) ν}
    (h : r.Step (lo a) (u.relabel _)) (h2 : r2.Step (hi a) r)
    (ih : middleClass Q b t (bottomRaw a (r2.relabel lam)) x ∈ braidingProduct lam ν Q hlen) :
    middleClass Q b t (bottomRaw a u) (x * (StendhalAlgebra.down Q _ h2 *
      StendhalAlgebra.down Q _ h)) ∈ braidingProduct lam ν Q hlen := by
  rw [StendhalAlgebra.down, StendhalAlgebra.down, ← map_mul]
  refine middleClass_mul_mem_of_slide hlen (u := u) ih
    [StendhalDiagram.right (hi a) (r2.relabel lam) (r.relabel lam),
      StendhalDiagram.right (lo a) (r.relabel lam) u]
    ⟨h2, rfl, h, rfl, rfl⟩ (fun y => ?_) ?_
  · exact braidingClass_underRaw_crossingMove _ _
      (Or.inr (Or.inl ⟨a, r2.relabel lam, r.relabel lam, u, h2, h, rfl, rfl⟩)) _ _ y
  · simp [rawWord, rawGen, bottomRaw, StendhalAlgebra.downF, Finsupp.linearCombination_single,
      genTop, genBottom, genPieces]

/-- A black strand that crosses both red strands of the lower crossing towards the left. -/
theorem middleClass_mul_upF_upF_mem
    {u : StendhalTriple lam ν} {r r2 : StendhalTriple (lam ∘ ⇑(redSwap b)) ν}
    (h : (u.relabel _).Step (hi a) r) (h2 : r.Step (lo a) r2)
    (ih : middleClass Q b t (bottomRaw a (r2.relabel lam)) x ∈ braidingProduct lam ν Q hlen) :
    middleClass Q b t (bottomRaw a u) (x * (StendhalAlgebra.up Q _ h2 *
      StendhalAlgebra.up Q _ h)) ∈ braidingProduct lam ν Q hlen := by
  rw [StendhalAlgebra.up, StendhalAlgebra.up, ← map_mul]
  refine middleClass_mul_mem_of_slide hlen (u := u) ih
    [StendhalDiagram.left (lo a) (r.relabel lam) (r2.relabel lam),
      StendhalDiagram.left (hi a) u (r.relabel lam)]
    ⟨h2, rfl, h, rfl, rfl⟩ (fun y => ?_) ?_
  · exact braidingClass_underRaw_crossingMove _ _
      (Or.inl ⟨a, u, r.relabel lam, r2.relabel lam, h, h2, rfl, rfl⟩) _ _ y
  · simp [rawWord, rawGen, bottomRaw, StendhalAlgebra.upF, Finsupp.linearCombination_single,
      genTop, genBottom, genPieces]

variable (Q lam ν b) in
/-- The quiver Hecke algebra on all strands onto the algebra between the two crossings. -/
noncomputable def middleHom :
    KLRAlgebra (TensorProductAlgebra.redDatum Q (lam ∘ ⇑(redSwap b))) (allLabels l ν) →ₐ[k]
      StendhalAlgebra Q (lam ∘ ⇑(redSwap b)) ν :=
  StendhalAlgebra.ofRedStrands (TensorProductAlgebra.isRedStrandDatum_redDatum _)

/-- Its value on an idempotent. -/
theorem middleHom_idem (i : KLRAlgebra.Seq (allLabels l ν)) :
    middleHom lam ν Q b (KLRAlgebra.idem _ i) = StendhalAlgebra.imageIdem Q _ i :=
  StendhalAlgebra.ofRedStrands_mk_ι _ (Sum.inl i)

/-- Its value on a dot. -/
theorem middleHom_dot (p : Fin (Multiset.card (allLabels l ν)))
    (i : KLRAlgebra.Seq (allLabels l ν)) :
    middleHom lam ν Q b (KLRAlgebra.dot _ p i) = StendhalAlgebra.imageDot Q _ p i :=
  StendhalAlgebra.ofRedStrands_mk_ι _ (Sum.inr (Sum.inl (p, i)))

/-- Its value on a crossing. -/
theorem middleHom_cross (p : Fin (Multiset.card (allLabels l ν) - 1))
    (i : KLRAlgebra.Seq (allLabels l ν)) :
    middleHom lam ν Q b (KLRAlgebra.cross _ p i) = StendhalAlgebra.imageCross Q _ p i :=
  StendhalAlgebra.ofRedStrands_mk_ι _ (Sum.inr (Sum.inr (p, i)))

variable (Q lam ν b) in
/-- Every element of the algebra between the crossings is read among all strands. -/
theorem middleHom_surjective : Function.Surjective (middleHom lam ν Q b) := by
  intro y
  obtain ⟨P, rfl⟩ : ∃ P, StendhalAlgebra.mk Q _ P = y := RingQuot.mkAlgHom_surjective k _ y
  induction P using FreeAlgebra.induction with
  | grade0 r => exact ⟨algebraMap k _ r, by rw [AlgHom.commutes, AlgHom.commutes]⟩
  | grade1 g =>
    obtain ⟨g', -, hg⟩ :=
      StendhalAlgebra.exists_redStrandValue_eq (Q := Q) (c := fun _ _ => 2) (fun _ => rfl) g
    exact ⟨KLRAlgebra.mk _ (FreeAlgebra.ι k g'),
      (StendhalAlgebra.ofRedStrands_mk_ι _ g').trans hg⟩
  | mul x y hx hy =>
    obtain ⟨x', hx⟩ := hx
    obtain ⟨y', hy⟩ := hy
    exact ⟨x' * y', by rw [map_mul, map_mul, hx, hy]⟩
  | add x y hx hy =>
    obtain ⟨x', hx⟩ := hx
    obtain ⟨y', hy⟩ := hy
    exact ⟨x' + y', by rw [map_add, map_add, hx, hy]⟩

/-- The labels of all strands of a triple, which do not see the red weights. -/
noncomputable abbrev labelsAt (b : Fin (l - 1)) (u : StendhalTriple lam ν) :
    KLRAlgebra.Seq (allLabels l ν) :=
  (u.relabel (lam ∘ ⇑(redSwap b))).withRedStrands

/-- Only the part between the sequences of the two ends counts. -/
theorem middleClass_middleHom_between {u : StendhalTriple lam ν}
    (ht : t.kappa (lo b) = t.kappa (hi b))
    (y : KLRAlgebra (TensorProductAlgebra.redDatum Q (lam ∘ ⇑(redSwap b))) (allLabels l ν)) :
    middleClass Q (w := w) b t (bottomRaw a u) ((middleHom lam ν Q b) y) =
      middleClass Q b t (bottomRaw a u) ((middleHom lam ν Q b) (KLRAlgebra.idem _ (labelsAt b t) *
        (y * KLRAlgebra.idem _ (labelsAt b u)))) := by
  rw [map_mul (middleHom lam ν Q b), map_mul (middleHom lam ν Q b), middleHom_idem, middleHom_idem,
    StendhalAlgebra.imageIdem_withRedStrands, StendhalAlgebra.imageIdem_withRedStrands,
    middleClass_idem_mul ht, middleClass_mul_idem]

/-- Dots and idempotents slide down through the lower crossing. -/
theorem middleClass_mul_dots_mem
    {y : KLRAlgebra (TensorProductAlgebra.redDatum Q (lam ∘ ⇑(redSwap b))) (allLabels l ν)}
    (ih : ∀ u : StendhalTriple lam ν, u.kappa (lo a) = u.kappa (hi a) →
      middleClass Q b t (bottomRaw a u) ((middleHom lam ν Q b) y) ∈ braidingProduct lam ν Q hlen)
    {p : KLRAlgebra (TensorProductAlgebra.redDatum Q (lam ∘ ⇑(redSwap b))) (allLabels l ν)}
    (hp : p ∈ KLRAlgebra.strandSub _ (allLabels l ν) 0)
    {u : StendhalTriple lam ν} (hu : u.kappa (lo a) = u.kappa (hi a)) :
    middleClass Q b t (bottomRaw a u) ((middleHom lam ν Q b) (y * p)) ∈
      braidingProduct lam ν Q hlen := by
  revert y u
  refine Algebra.adjoin_induction (p := fun p _ => ∀ {y}, (∀ u : StendhalTriple lam ν,
      u.kappa (lo a) = u.kappa (hi a) →
        middleClass Q b t (bottomRaw a u) ((middleHom lam ν Q b) y) ∈
          braidingProduct lam ν Q hlen) →
      ∀ {u : StendhalTriple lam ν}, u.kappa (lo a) = u.kappa (hi a) →
        middleClass Q b t (bottomRaw a u) ((middleHom lam ν Q b) (y * p)) ∈
          braidingProduct lam ν Q hlen)
    ?_ ?_ ?_ ?_ hp
  · rintro x ((⟨i, rfl⟩ | ⟨c, rfl⟩) | ⟨c, hc, rfl⟩) y ih u hu
    · rw [map_mul, middleHom_idem]
      by_cases hs : ∃ s : StendhalTriple (lam ∘ ⇑(redSwap b)) ν, s.withRedStrands = i
      · obtain ⟨s, rfl⟩ := hs
        rw [StendhalAlgebra.imageIdem_withRedStrands]
        exact middleClass_mul_gen_mem hlen ih hu (Sum3.in₀ s) rfl rfl
      · rw [StendhalAlgebra.imageIdem_eq_zero Q _ hs, mul_zero, map_zero]
        exact zero_mem _
    · rw [KLRAlgebra.dotSum, Finset.mul_sum, map_sum, map_sum]
      refine sum_mem fun i _ => ?_
      rw [map_mul, middleHom_dot]
      by_cases hs : ∃ s : StendhalTriple (lam ∘ ⇑(redSwap b)) ν, s.withRedStrands = i
      · obtain ⟨s, rfl⟩ := hs
        obtain ⟨z | m, rfl⟩ := s.strandPos.surjective c
        · rw [StendhalAlgebra.imageDot_black]
          exact middleClass_mul_gen_mem hlen ih hu (Sum3.in₁ (z, s)) rfl rfl
        · rw [StendhalAlgebra.imageDot_red Q _ (s.withRedStrands_strandPos (Sum.inr m)), mul_zero,
            map_zero]
          exact zero_mem _
      · rw [StendhalAlgebra.imageDot_eq_zero Q _ c hs, mul_zero, map_zero]
        exact zero_mem _
    · exact absurd hc (Nat.not_lt_zero _)
  · intro r y ih u hu
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul, map_smul]
    exact Submodule.smul_mem _ r (ih u hu)
  · intro x x' _ _ hx hx' y ih u hu
    rw [mul_add, map_add, map_add]
    exact add_mem (hx ih hu) (hx' ih hu)
  · intro x x' _ _ hx hx' y ih u hu
    rw [← mul_assoc]
    exact hx' (fun u' hu' => hx ih hu') hu

variable (hfar : (a : ℕ) + 2 ≤ b ∨ (b : ℕ) + 2 ≤ a)

include hfar in
/-- The products of crossings between the two red crossings give products. -/
theorem middleClass_tauWord_mem (n : ℕ)
    (IH : ∀ m < n, ∀ x ∈ wordSpan (TensorProductAlgebra.redDatum Q (lam ∘ ⇑(redSwap b)))
      (allLabels l ν) m, ∀ t u : StendhalTriple lam ν, t.kappa (lo b) = t.kappa (hi b) →
        u.kappa (lo a) = u.kappa (hi a) →
          middleClass Q b t (bottomRaw a u) ((middleHom lam ν Q b) x) ∈
            braidingProduct lam ν Q hlen)
    (d : List ℕ) (hd : d.length = n) {u : StendhalTriple lam ν}
    (ht : t.kappa (lo b) = t.kappa (hi b)) (hu : u.kappa (lo a) = u.kappa (hi a)) :
    middleClass Q b t (bottomRaw a u) ((middleHom lam ν Q b) (tauWord _ d)) ∈
      braidingProduct lam ν Q hlen := by
  classical
  set Q' := TensorProductAlgebra.redDatum Q (lam ∘ ⇑(redSwap b)) with hQ'
  set v := wordPerm (Multiset.card (allLabels l ν)) d with hv
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [List.length_eq_zero_iff.1 hd, KLRAlgebra.tauWord_nil, map_one]
    exact middleClass_one_mem hlen hfar ht hu
  have hlow : ∀ x ∈ wordSpan Q' (allLabels l ν) (n - 1),
      middleClass Q b t (bottomRaw a u) ((middleHom lam ν Q b) x) ∈ braidingProduct lam ν Q hlen :=
    fun x hx => IH (n - 1) (by omega) x hx t u ht hu
  rcases (KLRAlgebra.invCount_wordPerm_le (Multiset.card (allLabels l ν)) d).lt_or_eq
    with hlt | hred
  · exact hlow _ (hd ▸ tauWord_mem_wordSpan_of_lt Q' hlt)
  by_cases hcomp : labelsAt b t = (labelsAt b u).comp v⁻¹
  swap
  · rw [middleClass_middleHom_between ht, idem_mul_tauWord_mul_idem_of_ne Q' d hcomp, map_zero,
      map_zero]
    exact zero_mem _
  have hv1 := fun m => apply_strandPos_red hcomp m
  have hu1 : ((u.relabel (lam ∘ ⇑(redSwap b))).strandPos (Sum.inr (hi a)) : ℕ) =
      ((u.relabel (lam ∘ ⇑(redSwap b))).strandPos (Sum.inr (lo a)) : ℕ) + 1 := by
    rw [StendhalTriple.strandPos_inr, StendhalTriple.strandPos_inr, KLRAlgebra.hi_val,
      KLRAlgebra.lo_val, show (u.relabel (lam ∘ ⇑(redSwap b))).kappa (hi a) =
        (u.relabel (lam ∘ ⇑(redSwap b))).kappa (lo a) from hu.symm]
    omega
  by_cases hta : t.kappa (lo a) = t.kappa (hi a)
  swap
  · -- a descent at the top between the red strands of the lower crossing
    have hlt : ((t.relabel (lam ∘ ⇑(redSwap b))).kappa (lo a) : ℕ) <
        (t.relabel (lam ∘ ⇑(redSwap b))).kappa (hi a) :=
      lt_of_le_of_ne (Fin.le_def.1 (t.kappa.monotone (Fin.le_def.2 (by simp))))
        fun e => hta (Fin.ext e)
    obtain ⟨c, c', hc, h1, h2, h3⟩ := exists_descent v⁻¹
      (p := (t.relabel (lam ∘ ⇑(redSwap b))).strandPos (Sum.inr (lo a)))
      (q := (t.relabel (lam ∘ ⇑(redSwap b))).strandPos (Sum.inr (hi a))) (by
        rw [Fin.le_def, StendhalTriple.strandPos_inr, StendhalTriple.strandPos_inr,
          KLRAlgebra.hi_val, KLRAlgebra.lo_val]
        omega) (by
        rw [← hv1, ← hv1, Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          hv1, hv1, hu1, StendhalTriple.strandPos_inr (s := t.relabel _),
          StendhalTriple.strandPos_inr (s := t.relabel _), KLRAlgebra.hi_val, KLRAlgebra.lo_val]
        omega)
    obtain ⟨d', rfl, rfl⟩ : ∃ d', lo d' = c ∧ hi d' = c' :=
      ⟨⟨c, by have := c'.isLt; omega⟩, rfl, Fin.ext hc.symm⟩
    obtain ⟨r, hr, hsub⟩ := exists_tauWord_sub_tau_mul_mem Q' hred h3
    rw [← sub_add_cancel (tauWord Q' d) (tau Q' (allLabels l ν) d' * tauWord Q' r), map_add,
      map_add]
    refine add_mem (hlow _ (hd ▸ hsub)) ?_
    rw [map_mul, ← middleClass_idem_mul ht, ← mul_assoc,
      ← StendhalAlgebra.imageIdem_withRedStrands, ← middleHom_idem, ← map_mul,
      KLRAlgebra.tau_of_lt Q' d'.isLt, KLRAlgebra.idem_mul_crossSum, middleHom_cross]
    rcases exists_gen_imageCross Q (lam ∘ ⇑(redSwap b)) d' ((labelsAt b t).swap d') with
      he | ⟨g, he, hg⟩
    · rw [he, zero_mul, map_zero]
      exact zero_mem _
    rw [he]
    have hout : ∀ m, (m = lo b ∨ m = hi b) →
        (labelsAt b t).swap d' (lo d') ≠ Sum.inr m ∧
          (labelsAt b t).swap d' (hi d') ≠ Sum.inr m := by
      intro m hm
      have hm' : m < lo a ∨ hi a < m := by
        rcases hm with rfl | rfl <;>
          simp only [Fin.lt_def, KLRAlgebra.lo_val, KLRAlgebra.hi_val] <;> omega
      rw [KLRAlgebra.Seq.swap_apply, KLRAlgebra.Seq.swap_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      constructor <;> intro e <;>
        have e1 := congrArg Fin.val ((t.relabel _).eq_strandPos_of_red e)
      all_goals
        rcases hm' with hm' | hm'
        · have := strandPos_red_lt (s := t.relabel (lam ∘ ⇑(redSwap b))) hm'
          simp only [Fin.le_def] at h1 h2
          omega
        · have := strandPos_red_lt (s := t.relabel (lam ∘ ⇑(redSwap b))) hm'
          simp only [Fin.le_def] at h1 h2
          omega
    exact middleClass_gen_mul_mem hlen
      (fun t' ht' => IH r.length (by omega) _ (tauWord_mem_wordSpan Q' r) t' u ht' hu) ht g
      (hg _ (hout _ (Or.inl rfl)).1 (hout _ (Or.inl rfl)).2)
      (hg _ (hout _ (Or.inr rfl)).1 (hout _ (Or.inr rfl)).2)
  -- a descent at the bottom
  obtain ⟨c, c', hc, hdesc⟩ := exists_descent_of_invCount_pos v (by rw [hv, hred]; omega)
  obtain ⟨d', rfl, rfl⟩ : ∃ d', lo d' = c ∧ hi d' = c' :=
    ⟨⟨c, by have := c'.isLt; omega⟩, rfl, Fin.ext hc.symm⟩
  obtain ⟨r, hr, hrred, hrperm, hsub⟩ := exists_tauWord_sub_mul_tau_mem Q' hred hdesc
  rw [← sub_add_cancel (tauWord Q' d) (tauWord Q' r * tau Q' (allLabels l ν) d'), map_add, map_add]
  refine add_mem (hlow _ (hd ▸ hsub)) ?_
  rw [map_mul, ← middleClass_mul_idem, mul_assoc,
    ← StendhalAlgebra.imageIdem_withRedStrands, ← middleHom_idem,
      ← map_mul _ _ (KLRAlgebra.idem _ _),
    KLRAlgebra.tau_of_lt Q' d'.isLt, KLRAlgebra.crossSum_mul_idem]
  by_cases hav : ∀ m, (m = lo a ∨ m = hi a) →
      labelsAt b u (lo d') ≠ Sum.inr m ∧ labelsAt b u (hi d') ≠ Sum.inr m
  · rw [middleHom_cross]
    rcases exists_gen_imageCross Q (lam ∘ ⇑(redSwap b)) d' (labelsAt b u) with he | ⟨g, he, hg⟩
    · rw [he, mul_zero, map_zero]
      exact zero_mem _
    rw [he]
    exact middleClass_mul_gen_mem hlen
      (fun u' hu' => IH r.length (by omega) _ (tauWord_mem_wordSpan Q' r) t u' ht hu') hu g
      (hg _ (hav _ (Or.inl rfl)).1 (hav _ (Or.inl rfl)).2)
      (hg _ (hav _ (Or.inr rfl)).1 (hav _ (Or.inr rfl)).2)
  simp only [not_forall, not_and_or, not_ne_iff] at hav
  obtain ⟨m, hm, hav⟩ := hav
  have hA : (v ((u.relabel (lam ∘ ⇑(redSwap b))).strandPos (Sum.inr (hi a))) : ℕ) =
      v ((u.relabel (lam ∘ ⇑(redSwap b))).strandPos (Sum.inr (lo a))) + 1 := by
    rw [hv1, hv1, StendhalTriple.strandPos_inr, StendhalTriple.strandPos_inr, KLRAlgebra.hi_val,
      KLRAlgebra.lo_val, show (t.relabel (lam ∘ ⇑(redSwap b))).kappa (hi a) =
        (t.relabel (lam ∘ ⇑(redSwap b))).kappa (lo a) from hta.symm]
    omega
  have hdl : (lo d' : ℕ) = (d' : ℕ) := rfl
  have hdh : (hi d' : ℕ) = (d' : ℕ) + 1 := rfl
  rcases hav with hav | hav
  · -- the black strand on the right crosses the two red strands
    have em := (u.relabel (lam ∘ ⇑(redSwap b))).eq_strandPos_of_red hav
    obtain ⟨z | m', hz⟩ := (u.relabel (lam ∘ ⇑(redSwap b))).strandPos.surjective (hi d')
    swap
    · exact (not_red_red_descent hcomp hdesc hav (m' := m') (by
        rw [← hz, StendhalTriple.withRedStrands_strandPos]; rfl)).elim
    obtain rfl : m = hi a := hm.resolve_left fun e => by
      subst e
      have e1 : hi d' = (u.relabel (lam ∘ ⇑(redSwap b))).strandPos (Sum.inr (hi a)) := Fin.ext (by
        have := congrArg Fin.val em
        omega)
      exact Sum.inl_ne_inr ((u.relabel _).strandPos.injective (hz.trans e1))
    obtain ⟨r1, h, -⟩ := (u.relabel (lam ∘ ⇑(redSwap b))).exists_step_of_strandPos em hz.symm
    have hpos : (lo d' : ℕ) = ((u.relabel (lam ∘ ⇑(redSwap b))).strandPos (Sum.inr (hi a)) : ℕ) :=
      congrArg Fin.val em
    obtain ⟨d2, hd2⟩ : ∃ d2 : Fin (Multiset.card (allLabels l ν) - 1), (d2 : ℕ) + 1 = d' :=
      ⟨⟨(d' : ℕ) - 1, by have := d'.isLt; omega⟩, by simp only; omega⟩
    have hl2 : lo d2 = r1.strandPos (Sum.inr (lo a)) := Fin.ext (by
      rw [StendhalTriple.strandPos_inr, h.2.2 _ (KLRAlgebra.lo_ne_hi a)]
      have := StendhalTriple.strandPos_inr (u.relabel (lam ∘ ⇑(redSwap b))) (lo a)
      rw [KLRAlgebra.lo_val]
      omega)
    have hh2 : hi d2 = r1.strandPos (Sum.inl h.strand) := by
      rw [← h.lo_eq em]
      exact Fin.ext (by rw [KLRAlgebra.hi_val, KLRAlgebra.lo_val]; exact hd2)
    obtain ⟨r2, h2, -⟩ := r1.exists_step_of_strandPos hl2 hh2
    have ev2 : (lo d2 : ℕ) = ((u.relabel (lam ∘ ⇑(redSwap b))).strandPos (Sum.inr (lo a)) : ℕ) := by
      rw [KLRAlgebra.lo_val]
      omega
    obtain ⟨r', hr', hrred', -, hsub'⟩ := exists_tauWord_sub_mul_tau_mem Q' hrred (c := d2) (by
      rw [hrperm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        show hi d2 = lo d' from Fin.ext hd2, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
          (fun e => by have := congrArg Fin.val e; simp only [KLRAlgebra.lo_val] at this; omega)
          (fun e => by
            have := congrArg Fin.val e
            simp only [KLRAlgebra.lo_val, KLRAlgebra.hi_val] at this
            omega),
        show lo d2 = _ from Fin.ext ev2]
      rw [em, Fin.lt_def] at hdesc
      have hne : (v (hi d') : ℕ) ≠
          v ((u.relabel (lam ∘ ⇑(redSwap b))).strandPos (Sum.inr (lo a))) := fun e => by
        have := congrArg Fin.val (v.injective (Fin.ext e))
        omega
      rw [Fin.lt_def, ← hv]
      omega)
    rw [← sub_add_cancel (tauWord Q' r) (tauWord Q' r' * tau Q' (allLabels l ν) d2), map_add,
      add_mul, map_add]
    refine add_mem ?_ ?_
    · rw [← KLRAlgebra.crossSum_mul_idem, ← KLRAlgebra.tau_of_lt Q' d'.isLt, map_mul _ (tau _ _ _),
        ← mul_assoc, middleHom_idem, StendhalAlgebra.imageIdem_withRedStrands,
        middleClass_mul_idem, ← map_mul]
      refine hlow _ (wordSpan_mono Q' (show r.length - 1 + 1 ≤ n - 1 by omega)
        (mul_mem_wordSpan Q' hsub' ?_))
      simpa [KLRAlgebra.tauWord_cons, KLRAlgebra.tauWord_nil] using tauWord_mem_wordSpan Q' [↑d']
    · rw [map_mul _ (tauWord Q' r'), mul_assoc, ← map_mul, ← KLRAlgebra.idem_mul_cross,
      ← mul_assoc (tau _ _ _),
        ← h.withRedStrands_eq em, KLRAlgebra.tau_of_lt Q' d2.isLt, KLRAlgebra.crossSum_mul_idem,
        map_mul (middleHom lam ν Q b), middleHom_cross, middleHom_cross,
          StendhalAlgebra.imageCross_up h em,
        StendhalAlgebra.imageCross_up h2 hl2]
      have hj : (r2.relabel lam).kappa (lo a) = (r2.relabel lam).kappa (hi a) := Fin.ext (by
        show (r2.kappa (lo a) : ℕ) = r2.kappa (hi a)
        rw [h2.2.2 _ (KLRAlgebra.lo_ne_hi a).symm, h2.2.1, h.2.1,
          h.2.2 _ (KLRAlgebra.lo_ne_hi a)]
        exact congrArg (Nat.succ ·) (congrArg Fin.val hu))
      exact middleClass_mul_upF_upF_mem hlen h h2
        (IH r'.length (by omega) _ (tauWord_mem_wordSpan Q' r') t _ ht hj)
  · -- the black strand on the left crosses the two red strands
    have em := (u.relabel (lam ∘ ⇑(redSwap b))).eq_strandPos_of_red hav
    obtain ⟨z | m', hz⟩ := (u.relabel (lam ∘ ⇑(redSwap b))).strandPos.surjective (lo d')
    swap
    · exact (not_red_red_descent hcomp hdesc (m := m') (by
        rw [← hz, StendhalTriple.withRedStrands_strandPos]; rfl) hav).elim
    obtain rfl : m = lo a := hm.resolve_right fun e => by
      subst e
      have e1 : lo d' = (u.relabel (lam ∘ ⇑(redSwap b))).strandPos (Sum.inr (lo a)) := Fin.ext (by
        have := congrArg Fin.val em
        omega)
      exact Sum.inl_ne_inr ((u.relabel _).strandPos.injective (hz.trans e1))
    obtain ⟨r1, h, -⟩ := (u.relabel (lam ∘ ⇑(redSwap b))).exists_step_left_of_pos hz.symm em
    have hp := h.lo_eq_of_hi em
    have hpos : (hi d' : ℕ) = ((u.relabel (lam ∘ ⇑(redSwap b))).strandPos (Sum.inr (lo a)) : ℕ) :=
      congrArg Fin.val em
    obtain ⟨d2, hd2⟩ : ∃ d2 : Fin (Multiset.card (allLabels l ν) - 1), (d2 : ℕ) = d' + 1 :=
      ⟨⟨(d' : ℕ) + 1, by
        have := ((u.relabel (lam ∘ ⇑(redSwap b))).strandPos (Sum.inr (hi a))).isLt
        omega⟩, rfl⟩
    have hl2 : lo d2 = r1.strandPos (Sum.inl h.strand) := by
      rw [← h.hi_eq hp]
      exact Fin.ext (by rw [KLRAlgebra.hi_val, KLRAlgebra.lo_val]; exact hd2)
    have hh2 : hi d2 = r1.strandPos (Sum.inr (hi a)) := Fin.ext (by
      rw [StendhalTriple.strandPos_inr, ← h.2.2 _ (KLRAlgebra.lo_ne_hi a).symm]
      have := StendhalTriple.strandPos_inr (u.relabel (lam ∘ ⇑(redSwap b))) (hi a)
      rw [KLRAlgebra.hi_val]
      omega)
    obtain ⟨r2, h2, -⟩ := r1.exists_step_left_of_pos hl2 hh2
    have ev2 : (hi d2 : ℕ) = ((u.relabel (lam ∘ ⇑(redSwap b))).strandPos (Sum.inr (hi a)) : ℕ) := by
      rw [KLRAlgebra.hi_val]
      omega
    obtain ⟨r', hr', hrred', -, hsub'⟩ := exists_tauWord_sub_mul_tau_mem Q' hrred (c := d2) (by
      rw [hrperm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        show lo d2 = hi d' from Fin.ext hd2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
          (fun e => by
            have := congrArg Fin.val e
            simp only [KLRAlgebra.lo_val, KLRAlgebra.hi_val] at this
            omega)
          (fun e => by have := congrArg Fin.val e; simp only [KLRAlgebra.hi_val] at this; omega),
        show hi d2 = _ from Fin.ext ev2]
      rw [em, Fin.lt_def] at hdesc
      have hne : (v (lo d') : ℕ) ≠
          v ((u.relabel (lam ∘ ⇑(redSwap b))).strandPos (Sum.inr (hi a))) := fun e => by
        have := congrArg Fin.val (v.injective (Fin.ext e))
        omega
      rw [Fin.lt_def, ← hv]
      omega)
    rw [← sub_add_cancel (tauWord Q' r) (tauWord Q' r' * tau Q' (allLabels l ν) d2), map_add,
      add_mul, map_add]
    refine add_mem ?_ ?_
    · rw [← KLRAlgebra.crossSum_mul_idem, ← KLRAlgebra.tau_of_lt Q' d'.isLt, map_mul _ (tau _ _ _),
        ← mul_assoc, middleHom_idem, StendhalAlgebra.imageIdem_withRedStrands,
        middleClass_mul_idem, ← map_mul]
      refine hlow _ (wordSpan_mono Q' (show r.length - 1 + 1 ≤ n - 1 by omega)
        (mul_mem_wordSpan Q' hsub' ?_))
      simpa [KLRAlgebra.tauWord_cons, KLRAlgebra.tauWord_nil] using tauWord_mem_wordSpan Q' [↑d']
    · rw [map_mul _ (tauWord Q' r'), mul_assoc, ← map_mul, ← KLRAlgebra.idem_mul_cross,
      ← mul_assoc (tau _ _ _),
        h.withRedStrands_eq hp, KLRAlgebra.Seq.swap_swap, KLRAlgebra.tau_of_lt Q' d2.isLt,
        KLRAlgebra.crossSum_mul_idem, ← h.withRedStrands_eq hp, map_mul (middleHom lam ν Q b),
          middleHom_cross,
        middleHom_cross, StendhalAlgebra.imageCross_down h hp,
        StendhalAlgebra.imageCross_down h2 (h2.lo_eq_of_hi hh2)]
      have hj : (r2.relabel lam).kappa (lo a) = (r2.relabel lam).kappa (hi a) := Fin.ext (by
        show (r2.kappa (lo a) : ℕ) = r2.kappa (hi a)
        have e1 := h2.2.1
        have e2 := h.2.1
        have e3 := congrArg Fin.val (h2.2.2 _ (KLRAlgebra.lo_ne_hi a))
        have e4 := congrArg Fin.val (h.2.2 _ (KLRAlgebra.lo_ne_hi a).symm)
        have e5 : ((u.relabel (lam ∘ ⇑(redSwap b))).kappa (lo a) : ℕ) =
            (u.relabel (lam ∘ ⇑(redSwap b))).kappa (hi a) := congrArg Fin.val hu
        omega)
      exact middleClass_mul_downF_downF_mem hlen h h2
        (IH r'.length (by omega) _ (tauWord_mem_wordSpan Q' r') t _ ht hj)

include hfar in
/-- Whatever the black strands between the two crossings, the class is a sum of products. -/
theorem middleClass_mem (x : StendhalAlgebra Q (lam ∘ ⇑(redSwap b)) ν) {u : StendhalTriple lam ν}
    (ht : t.kappa (lo b) = t.kappa (hi b)) (hu : u.kappa (lo a) = u.kappa (hi a)) :
    middleClass Q b t (bottomRaw a u) x ∈ braidingProduct lam ν Q hlen := by
  obtain ⟨x, rfl⟩ := middleHom_surjective lam ν Q b x
  obtain ⟨n, hx⟩ := exists_mem_wordSpan _ x
  induction n using Nat.strong_induction_on generalizing x t u with
  | _ n IH =>
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨d, hd, p, hp, rfl⟩ := h
      refine middleClass_mul_dots_mem hlen (fun u' hu' => ?_) hp hu
      rcases hd.lt_or_eq with hlt | he
      · exact IH _ hlt ht hu' _ (tauWord_mem_wordSpan _ d)
      · exact middleClass_tauWord_mem hlen hfar n
          (fun m hm x hx t u ht hu => IH m hm ht hu x hx) d he ht hu'
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul, map_smul]; exact Submodule.smul_mem _ c hx

/-- The first crossing of red strands of a list that has one. -/
theorem exists_black_split (D : List (Piece lam ν)) {n : ℕ}
    (h : (D.map Piece.redCount).sum = n + 1) :
    ∃ U m v D', D = List.map Sum.inl U ++ redCross m v :: D' ∧
      (D'.map Piece.redCount).sum = n := by
  induction D with
  | nil => simp at h
  | cons p D ih =>
    rcases p with p | ⟨m, v⟩
    · obtain ⟨U, m, v, D', rfl, h'⟩ := ih (by simpa [Piece.redCount] using h)
      exact ⟨p :: U, m, v, D', rfl, h'⟩
    · exact ⟨[], m, v, D, rfl, by simp [Piece.redCount] at h ⊢; omega⟩

/-- A list without crossings of red strands has only black pieces. -/
theorem exists_map_inl_eq (D : List (Piece lam ν)) (h : (D.map Piece.redCount).sum = 0) :
    ∃ U, List.map Sum.inl U = D := by
  induction D with
  | nil => exact ⟨[], rfl⟩
  | cons p D ih =>
    rcases p with p | ⟨m, v⟩
    · obtain ⟨U, rfl⟩ := ih (by simpa [Piece.redCount] using h)
      exact ⟨p :: U, rfl⟩
    · simp [Piece.redCount] at h

variable (Q lam ν) in
include hfar in
/-- **The products of two crossings of four red strands span**: every diagram with the two
crossings is a combination of diagrams with the crossing of `σ` over that of `τ`. -/
theorem braidingProduct_eq_top : braidingProduct lam ν Q hlen = ⊤ := by
  classical
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ := braidingClass_surjective Q x
  induction y using WStendhalModule.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add y z hy hz => rw [map_add]; exact add_mem (hy trivial) (hz trivial)
  | smul i c =>
    rw [map_smul]
    refine Submodule.smul_mem _ c ?_
    obtain ⟨D, hD, hr, hi⟩ := exists_of_eq_toSpan (k := k) i
    rw [hi]
    generalize hs : i.1.relabel lam = s at hD ⊢
    generalize hT : i.2.1 = T at hD ⊢
    have hcount : (D.map Piece.redCount).sum = 1 + 1 := by
      rw [hr.2, hlen, inversions_redSwap, inversions_redSwap]
    obtain ⟨U, m, t', D', rfl, hD'⟩ := exists_black_split D hcount
    obtain ⟨F, m', u, D'', rfl, hD''⟩ := exists_black_split (n := 0) D' hD'
    obtain ⟨W, rfl⟩ := exists_map_inl_eq D'' hD''
    have hperm : redSwap m * redSwap m' = redSwap a * redSwap b := by
      have h := hr.1
      simp only [redPerm, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
        List.map_map] at h
      have hone : ∀ V : List (StendhalDiagram.Piece lam ν),
          (V.map ((Piece.redPerm : Piece lam ν → _) ∘ Sum.inl)).prod = 1 := fun V =>
        List.prod_eq_one fun p hp => by
          obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
          rfl
      rw [hone U, hone F, hone W, one_mul, one_mul, mul_one] at h
      rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv] at h
      exact h
    obtain ⟨c1, hU, ⟨hX, rfl, hD'⟩⟩ := IsStack.split hD
    obtain ⟨c2, hF, ⟨hY, rfl, hW⟩⟩ := IsStack.split hD'
    rcases eq_of_redSwap_mul_eq hfar hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show List.map Sum.inl U ++ redCross m t' :: (List.map Sum.inl F ++ redCross m' u ::
        List.map Sum.inl W) = (List.map Sum.inl U ++ [redCross m t']) ++ (List.map Sum.inl F ++
          redCross m' u :: List.map Sum.inl W) by simp]
      refine braidingClass_append_mem hlen
        (hU.append (show IsStack [redCross m t'] t' t' from ⟨hX, rfl, rfl⟩)) ⟨?_, ?_⟩
      · rw [redPerm_append, redPerm_map_inl, one_mul]
        simp [redPerm, redCross, Piece.redPerm]
      · rw [List.map_append, List.sum_append, sum_redCount_map_inl, inversions_redSwap]
        simp [redCross, Piece.redCount]
    · obtain ⟨P, hP⟩ := exists_rawWord_eq_prepend (k := k) (lam ∘ ⇑(redSwap m)) F hF
      have hmid := middleClass_mem hlen hfar (StendhalAlgebra.mk Q _ P) (t := t') hX (u := u) hY
      rw [middleClass_mk, hP] at hmid
      have e : (Finsupp.single (s, List.map Sum.inl U ++ redCross m t' :: (List.map Sum.inl F ++
          redCross m' u :: List.map Sum.inl W), T) 1 : Raw lam ν →₀ k) =
          prepend (U.map Sum.inl) T (underRaw s u (W.map Sum.inl)
            (prepend [redCross m t'] t' (prepend (F.map Sum.inl) t' (bottomRaw m' u)))) := by
        have h1 : IsStack [redCross m t'] t' t' := ⟨hX, rfl, rfl⟩
        simp only [bottomRaw, prepend, Finsupp.linearCombination_single, one_smul]
        rw [if_pos (show IsStack (F.map Sum.inl) u t' from hF), Finsupp.linearCombination_single,
          one_smul, if_pos h1, underRaw_single, if_pos rfl, Finsupp.linearCombination_single,
          one_smul, if_pos (show IsStack (U.map Sum.inl) t' T from hU)]
        simp [List.append_assoc]
      rw [e]
      exact braidingClass_prepend_mem (fun c y hy => smul_mem_braidingProduct hlen c hy) U hU
        (braidingClass_underRaw_mem (fun c y hy => op_smul_mem_braidingProduct hlen c hy) W hW
          hmid)

end Middle

end FloerLinks.Webster
