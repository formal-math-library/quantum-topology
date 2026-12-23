import Canon.Bridge.Proofs.Clasper.BraidBallStrand
import Canon.Lemmas.Braid.ArtinEndomorphism
import Canon.Lemmas.Braid.ArtinReverse
import Canon.Lemmas.Braid.ClosedBraidGroup
import Canon.Lemmas.Braid.PageTwist
import Canon.Lemmas.Links2.Proofs.Braid.WordHomotopy
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.CalculusWords

/-!
# Words whose tracks are carried into each other

`Canon.SlabTangle.Carries v w` asks for a diffeomorphism of space, supported in a box, that takes
every strand of the word `v` to the strand of `w` from the same place. By Artin's theorem this is
so exactly when the two words spell the same braid.

## Main results

* `Published2.Links.Braid.bottomPerm_eq`
* `Published2.Links.Braid.carries_iff_homotopic`
-/

noncomputable section

open scoped ContDiff Manifold unitInterval
open Set Function
open Real (smoothTransition)

namespace Published2.Links.Braid

open _root_.Braid (PlaneBraid BraidGroup artinWordEquiv artinLetterEquiv)
open _root_.Braid.Straighten
open Canon.BraidWord (strand box)
open Canon.SlabTangle (Carries bottomPerm)
open Clasper.BraidBall (blend)

variable {n : ℕ}

/-- The point of space at the height `h` over a point of the plane, with the places `0, …, n - 1`
moved to `1, …, n`. -/
private def spacePoint (z : ℂ) (h : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[z.re + 1, z.im, h]

/-- The point of the plane under a point of space. -/
private def planePoint (x : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨x 0 - 1, x 1⟩

private theorem planePoint_spacePoint (z : ℂ) (h : ℝ) : planePoint (spacePoint z h) = z := by
  apply Complex.ext <;> simp [planePoint, spacePoint]

private theorem continuous_planePoint : Continuous planePoint := by
  unfold planePoint
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

private theorem continuous_spacePoint : Continuous fun x : ℂ × ℝ => spacePoint x.1 x.2 := by
  unfold spacePoint
  fun_prop

/-- A diffeomorphism supported in the box takes the sliding strands of a word to its half turns. -/
private theorem exists_halfTurns (w : List (Fin (n - 1) × Bool)) :
    ∃ D : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      (∀ x ∉ box n, D x = x) ∧
        ∀ p z, D (strand w p z) = spacePoint (_root_.Braid.strand w p (w.length * (1 - z))) z := by
  have hout : ∀ s (p : Fin n), ∀ z ∉ Ioo (0 : ℝ) 1,
      blend w s p (w.length * (1 - z)) = blend w 0 p (w.length * (1 - z)) := fun s p z hz => by
    obtain ⟨h₀, h₁⟩ := Clasper.BraidBall.blend_re_im w s p (w.length * (1 - z))
    obtain ⟨g₀, g₁⟩ := Clasper.BraidBall.blend_re_im w 0 p (w.length * (1 - z))
    have e : _root_.Braid.ClosedBraid.blendPoint w s p (w.length * (1 - z)) =
        _root_.Braid.ClosedBraid.blendPoint w 0 p (w.length * (1 - z)) := by
      rcases not_and_or.1 hz with h | h
      · have h : (w.length : ℝ) ≤ w.length * (1 - z) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
        rw [_root_.Braid.ClosedBraid.blendPoint_after w s p h,
          _root_.Braid.ClosedBraid.blendPoint_after w 0 p h]
      · have h : (w.length : ℝ) * (1 - z) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
        rw [_root_.Braid.ClosedBraid.blendPoint_before w s p h,
          _root_.Braid.ClosedBraid.blendPoint_before w 0 p h]
    exact Complex.ext (by rw [h₀, g₀, e]) (by rw [h₁, g₁, e])
  let P : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun s p z =>
    spacePoint (blend w (smoothTransition s) p (w.length * (1 - z))) z
  suffices h : ∃ D : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      (∀ x ∉ box n, D x = x) ∧ ∀ p z, D (P 0 p z) = P 1 p z by
    obtain ⟨D, hD, h⟩ := h
    refine ⟨D, hD, fun p z => ?_⟩
    have h := h p z
    simp only [P, smoothTransition.zero, smoothTransition.one, Clasper.BraidBall.blend_one] at h
    rw [← h]
    congr 1
    ext j
    fin_cases j <;> simp [strand, spacePoint, blend]
  refine Canon.SlabTangle.exists_boxDiffeo_of_graphs (fun p => contDiff_euclidean.2 fun j => ?_)
    (fun s p z => rfl) (fun s p z hz => by simp only [P, smoothTransition.zero, hout _ p z hz])
    fun s _ z _ => ⟨fun p q e => ?_, fun p => ?_⟩
  · have h := (Clasper.BraidBall.contDiff_blend w p).comp (by fun_prop :
      ContDiff ℝ ∞ fun x : ℝ × ℝ => (smoothTransition x.1, w.length * (1 - x.2)))
    fin_cases j
    · exact (Complex.reCLM.contDiff.comp h).add contDiff_const
    · exact Complex.imCLM.contDiff.comp h
    · exact contDiff_snd
  · exact Clasper.BraidBall.blend_injective w ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
      _ ((planePoint_spacePoint _ z).symm.trans ((congrArg planePoint e).trans
        (planePoint_spacePoint _ z)))
  · obtain ⟨h₀, h₁, h₂⟩ := Clasper.BraidBall.blend_mem w ⟨smoothTransition.nonneg s,
      smoothTransition.le_one s⟩ p (w.length * (1 - z))
    rw [abs_lt] at h₂
    simp only [P, spacePoint, mem_Ioo]
    simp
    exact ⟨⟨by linarith, by linarith⟩, h₂⟩

/-- A map supported in the box keeps the open half-space on the left of its right face. -/
private theorem apply_lt {G : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hG : ∀ x ∉ box n, G x = x) {x : EuclideanSpace ℝ (Fin 3)} (hx : x 0 < n + 1) :
    G x 0 < n + 1 := by
  by_contra h
  rw [not_lt] at h
  have hm : G x ∈ closure {y : EuclideanSpace ℝ (Fin 3) | (n : ℝ) + 1 < y 0} := by
    have hc : Continuous fun t : ℝ => G x + t • EuclideanSpace.single 0 (1 : ℝ) := by fun_prop
    have hs : MapsTo (fun t : ℝ => G x + t • EuclideanSpace.single 0 (1 : ℝ)) (Ioi 0)
        {y : EuclideanSpace ℝ (Fin 3) | (n : ℝ) + 1 < y 0} := fun t (ht : 0 < t) => by
      simp
      linarith
    simpa using map_mem_closure hc (by simp : (0 : ℝ) ∈ closure (Ioi 0)) hs
  have hfix : G (G x) = G x := closure_minimal
    (fun y hy => hG y fun hb => absurd hb.1.2 (not_le.2 hy))
    (isClosed_eq G.continuous continuous_id) hm
  rw [G.injective hfix] at h
  exact absurd hx (not_lt.2 h)

/-- If the half turns of a word can be straightened in the box, the word acts trivially on the free
group. -/
private theorem artinWordEquiv_eq_self {u : List (Fin (n - 1) × Bool)}
    {G : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hG : ∀ x ∉ box n, G x = x) (h : ∀ (k : Fin n) z,
      G (spacePoint (_root_.Braid.strand u k (u.length * (1 - z))) z) = spacePoint (k : ℕ) z)
    (g : FreeGroup (Fin n)) : artinWordEquiv u g = g := by
  obtain ⟨ψ, hψ⟩ := exists_mulEquiv_freeGroup_page n
  obtain ⟨l, hl, hlg⟩ := VanKampen.exists_loopClass_eq (base_mem_page n) (ψ.symm g)
  have hl' := pushLoop_wordMap_mem_page u hl
  have key := mulEquiv_loopClass_pushLoop_wordMap ψ hψ u l hl hl'
  rw [hlg, ψ.apply_symm_apply] at key
  rw [← key, ← ψ.eq_symm_apply, ← hlg]
  refine (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ?_)).symm
  -- outside the box nothing moves
  have hout : ∀ {z : ℂ} {t : ℝ}, t < 0 ∨ 1 < t ∨ z = base n →
      planePoint (G (spacePoint z t)) = z := fun {z t} hz => by
    rw [hG _ fun hb => ?_, planePoint_spacePoint]
    obtain ⟨-, ⟨h₁, -⟩, h₂, h₃⟩ := hb
    rcases hz with hz | hz | rfl
    · exact absurd hz (not_lt.2 h₂)
    · exact absurd hz (not_lt.2 h₃)
    · norm_num [spacePoint, base] at h₁
  let F : I × I → ℂ := fun x =>
    planePoint (G (spacePoint (wordMap u (u.length * (3 * x.1 - 1)) (l x.2)) (2 - 3 * x.1)))
  have hF : Continuous F := continuous_planePoint.comp (G.continuous.comp
    (continuous_spacePoint.comp (((continuous_wordMap_prod u).comp (by fun_prop :
      Continuous fun x : I × I => (u.length * (3 * (x.1 : ℝ) - 1), l x.2))).prodMk (by fun_prop))))
  have hmem : ∀ x, F x ∈ page n := fun x => by
    have hre := (wordMap_re_lt_iff u (u.length * (3 * x.1 - 1)) (l x.2) n (by linarith)).2
      (hl x.2).1
    refine ⟨?_, fun k hk => (hl x.2).2 k ?_⟩
    · have h := apply_lt hG (x := spacePoint (wordMap u (u.length * (3 * x.1 - 1)) (l x.2))
        (2 - 3 * x.1)) (by simpa [spacePoint] using hre)
      exact sub_lt_iff_lt_add.2 h
    · set X := spacePoint (wordMap u (u.length * (3 * x.1 - 1)) (l x.2)) (2 - 3 * x.1) with hX
      have e : G X = spacePoint (k : ℕ) (G X 2) := by
        have h₀ : G X 0 - 1 = _ := congrArg Complex.re hk
        have h₁ : G X 1 = _ := congrArg Complex.im hk
        ext j
        fin_cases j
        exacts [sub_eq_iff_eq_add.1 h₀, h₁, rfl]
      rw [← h] at e
      have e := G.injective e
      have h₂ : 2 - 3 * (x.1 : ℝ) = G X 2 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) e
      have h₃ := congrArg planePoint e
      rw [planePoint_spacePoint, hX, planePoint_spacePoint, ← hX, ← h₂, ← wordMap_natCast] at h₃
      refine wordMap_injective u _ (h₃.trans ?_)
      ring_nf
  refine ⟨{
    toFun := fun x => ⟨F x, hmem x⟩
    continuous_toFun := hF.subtype_mk _
    map_zero_left := fun t => Subtype.ext ?_
    map_one_left := fun t => Subtype.ext ?_
    prop' := fun s t ht => Subtype.ext ?_ }⟩
  · refine (hout (by norm_num)).trans (wordMap_of_nonpos u ?_ _)
    simp
  · refine (hout (by norm_num)).trans (wordMap_of_length_le u ?_ _)
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by norm_num)
  · have hb : l t = base n := by
      rcases ht with rfl | rfl
      exacts [l.source, l.target]
    show planePoint (G (spacePoint (wordMap u _ (l t)) _)) = l t
    rw [hb, wordMap_base, hout (.inr (.inr rfl))]

/-- A word that acts trivially on the free group spells the trivial braid. -/
private theorem mk_eq_one {u : List (Fin (n - 1) × Bool)} (h : ∀ g, artinWordEquiv u g = g) :
    BraidGroup.mk n (FreeGroup.mk u) = 1 := by
  obtain ⟨ρ, hρ⟩ := _root_.Braid.exists_artinRepresentation n
  have hletter : ∀ (a : Fin (n - 1) × Bool) g,
      ρ (BraidGroup.mk n (FreeGroup.mk [a])) g = artinLetterEquiv a g := by
    rintro ⟨i, b⟩ g
    cases b
    · have e : BraidGroup.mk n (FreeGroup.mk [(i, false)]) = (BraidGroup.σ i)⁻¹ := rfl
      rw [e, map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, hρ]
      exact ((artinLetterEquiv (i, true)).apply_symm_apply g).symm
    · exact hρ i g
  have key : ∀ (w : List (Fin (n - 1) × Bool)) g,
      ρ (BraidGroup.mk n (FreeGroup.mk w)) g = artinWordEquiv w.reverse g := by
    intro w g
    induction w with
    | nil => exact DFunLike.congr_fun (map_one ρ) g
    | cons a w ih =>
      have e : BraidGroup.mk n (FreeGroup.mk (a :: w)) =
          BraidGroup.mk n (FreeGroup.mk [a]) * BraidGroup.mk n (FreeGroup.mk w) := rfl
      rw [e, map_mul, MulAut.mul_apply, ih, hletter, List.reverse_cons,
        _root_.Braid.artinWordEquiv_append]
      rfl
  refine _root_.Braid.artinRepresentation_injective hρ (MulEquiv.ext fun g => ?_)
  rw [key, map_one, MulAut.one_apply, ← _root_.Braid.prefixFlip_prefixFlip (artinWordEquiv _ g),
    _root_.Braid.prefixFlip_artinWordEquiv_reverse, (artinWordEquiv u).symm_apply_eq.2 (h _).symm,
    _root_.Braid.prefixFlip_prefixFlip]

/-- Words for one braid have tracks that are carried into each other. -/
private theorem carries_of_mk_eq {v w : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk v) = BraidGroup.mk n (FreeGroup.mk w)) : Carries v w :=
  Canon.SlabTangle.carries_of_ofWord_eq (by
    rw [← _root_.Braid.groupEquiv_mk, ← _root_.Braid.groupEquiv_mk, h])

/-- A word whose tracks can be straightened in the box spells the trivial braid. -/
private theorem mk_eq_one_of_carries {u : List (Fin (n - 1) × Bool)} (h : Carries u []) :
    BraidGroup.mk n (FreeGroup.mk u) = 1 := by
  obtain ⟨D, hD, hDs⟩ := h
  obtain ⟨E, hE, hEs⟩ := exists_halfTurns u
  refine mk_eq_one (artinWordEquiv_eq_self (G := E.symm.trans D)
    (fun x hx => Canon.SlabTangle.trans_eq_self
      (fun y hy => Canon.SlabTangle.symm_eq_self hE hy) hD hx) fun k z => ?_)
  rw [← hEs, Diffeomorph.coe_trans, comp_apply, Diffeomorph.symm_apply_apply, hDs,
    Canon.BraidWord.strand_nil]
  simp [spacePoint]

/-- Words whose tracks are carried into each other spell one braid. -/
private theorem mk_eq_of_carries {v w : List (Fin (n - 1) × Bool)} (h : Carries v w) :
    BraidGroup.mk n (FreeGroup.mk v) = BraidGroup.mk n (FreeGroup.mk w) := by
  have key : ∀ u, BraidGroup.mk n (FreeGroup.mk (u ++ FreeGroup.invRev w)) =
      BraidGroup.mk n (FreeGroup.mk u) * (BraidGroup.mk n (FreeGroup.mk w))⁻¹ := fun u => by
    rw [← map_inv, ← map_mul, FreeGroup.inv_mk, FreeGroup.mul_mk]
  have h₁ : Carries (v ++ FreeGroup.invRev w) (w ++ FreeGroup.invRev w) := by
    simpa using h.context [] (FreeGroup.invRev w)
  have h₂ := mk_eq_one_of_carries (h₁.trans (carries_of_mk_eq (by
    rw [key, mul_inv_cancel]
    exact (map_one _).symm)))
  rwa [key, mul_inv_eq_one] at h₂

/-- **The bottom places of a word.** For every word `w`, `Canon.SlabTangle.bottomPerm w` is the
inverse of the permutation `Braid.BraidGroup.toPerm` of the braid of `w`. -/
theorem bottomPerm_eq (w : List (Fin (n - 1) × Bool)) :
    bottomPerm w = (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)))⁻¹ := by
  rw [bottomPerm, ← _root_.Braid.groupEquiv_mk, _root_.Braid.toPerm_groupEquiv]

/-- **Words carried into each other.** Let `β` and `γ` be the geometric braids of the words `v` and
`w`, moved to the places `1, …, n` and run through from the top to the bottom. A diffeomorphism
supported in the box takes the tracks of `v` to those of `w` exactly when `β` can be deformed to
`γ`. -/
theorem carries_iff_homotopic {v w : List (Fin (n - 1) × Bool)} {β γ : PlaneBraid n}
    (hβ : β.carrier = {x : ℂ × I |
      !₂[x.1.re - 1, x.1.im, 1 - (x.2 : ℝ)] ∈ _root_.Braid.geometricBraid v})
    (hγ : γ.carrier = {x : ℂ × I |
      !₂[x.1.re - 1, x.1.im, 1 - (x.2 : ℝ)] ∈ _root_.Braid.geometricBraid w}) :
    Carries v w ↔ β.Homotopic γ :=
  ⟨fun h => (homotopic_iff_mk_eq hβ hγ).2 (mk_eq_of_carries h),
    fun h => carries_of_mk_eq ((homotopic_iff_mk_eq hβ hγ).1 h)⟩

end Published2.Links.Braid
