import Canon.Lemmas.FurtherTheorems.AnnularNets.Cut
import Canon.Lemmas.FurtherTheorems.AnnularNets.OneStrand
import Canon.Lemmas.FurtherTheorems.AnnularNets.Replace

/-!
# Nets on the annulus are cut nets

The map from the nets on the annulus to the morphisms of the tube category is bijective: every cut
net is drawn on the annulus with one strand across a radius, a slide moves the radius, and every net
is equal to such a drawing.

## Main definitions and results

* `FurtherTheorems.AnnularNets.cutHom`: the cut net of the value off the strand.
* `FurtherTheorems.AnnularNets.exists_slide`: one net cut along two radii.
* `FurtherTheorems.AnnularNets.toTube_bijective`.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets

universe w v u

/-- The line on the sides of a rectangle with one strand on its left and one on its right. -/
theorem strand_line {C : Type u} (X Y : C) (V W : List (C × Bool)) :
    W ++ ([(Y, true)] ++ (oppositeLine V ++ [(X, false)])) =
      (W ++ [(Y, true)]) ++ oppositeLine ([(X, true)] ++ V) := by
  rw [oppositeLine_append, List.append_assoc]
  rfl

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The values of the rectangle off a radius are the morphisms between the strands on its sides. -/
noncomputable def cutHom (X Y : C) (V W : CirclePoints C) :
    (𝟙_ C ⟶ lineObj (downLine W.points ++ ([(Y, true)] ++
      (oppositeLine (downLine V.points) ++ [(X, false)])))) ≃ₗ[k]
        (X ⊗ lineObj (downLine V.points) ⟶ lineObj (downLine W.points) ⊗ Y) :=
  strandEquiv k X Y _ _ (strand_line _ _ _ _)

/-- The morphism of a value on an equal line. -/
theorem heq_cutHom_symm {X Y : C} {V W : CirclePoints C} {L : List (C × Bool)}
    (h : L = (downLine W.points ++ [(Y, true)]) ++ oppositeLine ([(X, true)] ++ downLine V.points))
    {c : 𝟙_ C ⟶ lineObj L} {f : X ⊗ lineObj (downLine V.points) ⟶ lineObj (downLine W.points) ⊗ Y}
    (e : strandEquiv k X Y _ _ h c = f) : HEq c ((cutHom k X Y V W).symm f) := by
  obtain rfl : L = downLine W.points ++ ([(Y, true)] ++
    (oppositeLine (downLine V.points) ++ [(X, false)])) := by
    rw [h, strand_line]
  exact heq_of_eq ((LinearEquiv.eq_symm_apply _).2 e)

variable {V W : CirclePoints C} {a₁ b₁ a₂ b₂ β : ℝ}

/-- **One net cut along two radii**, with a morphism `φ` between the strands across them. -/
theorem exists_slide (hC : IsUnitCentral C) (h0 : 0 < a₁) (h₁ : a₁ < b₁) (h₁₂ : b₁ < a₂)
    (h₂ : a₂ < b₂) (hβ : b₂ < β) (hVW : IsBase V W β) {X Y : C} (φ : X ⟶ Y)
    (g : Y ⊗ lineObj (downLine V.points) ⟶ lineObj (downLine W.points) ⊗ X) :
    ∃ N : Net V W, IsCut N a₁ b₁ X ((cutHom k X X V W).symm (φ ▷ _ ≫ g)) ∧
      IsCut N a₂ b₂ Y ((cutHom k Y Y V W).symm (g ≫ _ ◁ φ)) := by
  have hβ1 := hVW.lt_one
  obtain ⟨c₀, hl, hr⟩ := exists_strandVal k φ
  obtain ⟨N, HX, HY, hf, hg⟩ := exists_twoColumns hC h0 h₁ h₁₂ h₂ hβ hVW c₀
    ((cutHom k Y X V W).symm g)
  refine ⟨N, ⟨HX, ?_⟩, HY, ?_⟩
  · obtain ⟨-, hg'⟩ := HY.extend_left N.toColouredGraph h₂ (by linarith) (by linarith)
      one_half_pos (by norm_num) hg
    obtain ⟨eX, H⟩ := hcomp_patch N.toColouredGraph h₁₂ (by linarith) (by linarith) one_pos hf hg'
    exact isSquareValue_congr H rfl rfl (List.append_nil _) rfl (heq_cutHom_symm k
      (by rw [List.append_nil]; exact strand_line _ _ _ _)
      ((hl eX (strand_line _ _ _ _) _ _).trans
        (congrArg _ ((cutHom k Y X V W).apply_symm_apply g))))
  · obtain ⟨-, hg'⟩ := HX.add_one.extend_right N.toColouredGraph (a := b₂) (by linarith)
      (by linarith) (by linarith) one_half_pos (by norm_num) hg
    rw [← patch_add_one] at hf
    obtain ⟨eX, H⟩ := hcomp_patch N.toColouredGraph (by linarith) (by linarith) (by linarith)
      one_pos hg' hf
    exact isSquareValue_congr H (List.append_nil _) rfl rfl rfl (heq_cutHom_symm k
      (by rw [List.append_nil]; exact strand_line _ _ _ _)
      ((hr eX (strand_line _ _ _ _) _ _).trans
        (congrArg (· ≫ _) ((cutHom k Y X V W).apply_symm_apply g))))

include k in
/-- **Nets with given strands across two radii** and the same value off each of them. -/
theorem exists_isCut_isCut (hC : IsUnitCentral C) (h0 : 0 < a₁) (h₁ : a₁ < b₁) (h₁₂ : b₁ < a₂)
    (h₂ : a₂ < b₂) (hβ : b₂ < β) (hVW : IsBase V W β) {X : C}
    (c : 𝟙_ C ⟶ lineObj (downLine W.points ++ ([(X, true)] ++
      (oppositeLine (downLine V.points) ++ [(X, false)])))) :
    ∃ N : Net V W, IsCut N a₁ b₁ X c ∧ IsCut N a₂ b₂ X c := by
  simpa using exists_slide k hC h0 h₁ h₁₂ h₂ hβ hVW (𝟙 X) (cutHom k X X V W c)

variable {a b : ℝ} {X : C} {c : 𝟙_ C ⟶ lineObj (downLine W.points ++ ([(X, true)] ++
  (oppositeLine (downLine V.points) ++ [(X, false)])))} {N N' : Net V W}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Nets with one strand and one value have one class. -/
theorem IsCut.mk_eq (hC : IsUnitCentral C) (hab : a < b) (hb : b < a + 1) (hVW : IsBase V W b)
    (H : IsCut N a b X c) (H' : IsCut N' a b X c) : NetHom.mk k N = NetHom.mk k N' := by
  have := sum_mk_eq_zero_of_isCut k hC hab hb hVW ![1, -1] ![N, N'] (c := fun _ => c)
    (fun i => by fin_cases i; exacts [H, H']) (by simp)
  simpa [← sub_eq_add_neg, sub_eq_zero] using this

/-- The class of a net cut along a radius. -/
theorem IsCut.toTube_eq (hC : IsUnitCentral C) (hab : a < b) (hb : b < a + 1)
    (hVW : IsBase V W b) (H : IsCut N a b X c) :
    toTube k hC (NetHom.mk k N) = TensorCat.Tube.mk k X (cutHom k X X V W c) := by
  have H₂ := H.bar.isSquareValue hab (s := 0) (t := 1) one_half_pos (by norm_num)
  rw [← patch_add_one] at H₂
  obtain ⟨eM, h, e⟩ := toTube_mk_of_values k hC N hVW (by linarith) (by linarith) H.value H₂
  rw [e, cutClass_strand]
  congr 1
  have key := (hGlue_parallel_right eM rfl c).symm.trans (heq_cutHom_symm k h rfl)
  exact ((LinearEquiv.eq_symm_apply _).1 (eq_of_heq key)).symm

/-- The nets with one strand across a radius are linear in the cut net. -/
theorem exists_ofCut (hC : IsUnitCentral C) (h0 : 0 < a) (hab : a < b) (hb : b < β)
    (hVW : IsBase V W β) (X : C) :
    ∃ ψ : (X ⊗ lineObj (downLine V.points) ⟶ lineObj (downLine W.points) ⊗ X) →ₗ[k] NetHom k V W,
      ∀ {c N}, IsCut N a b X c → ψ (cutHom k X X V W c) = NetHom.mk k N := by
  have hb1 : b < a + 1 := by linarith [hVW.lt_one]
  have hb' := hVW.of_lt (h0.trans hab) hb
  obtain ⟨x, hbx, hx⟩ := exists_between hb
  obtain ⟨y, hxy, hy⟩ := exists_between hx
  choose N hN hN' using exists_isCut_isCut k hC h0 hab hbx hxy hy hVW (X := X)
  refine ⟨{ toFun := fun c => NetHom.mk k (N c), map_add' := fun c c' => ?_,
            map_smul' := fun x c => ?_ } ∘ₗ (cutHom k X X V W).symm.toLinearMap,
    fun {c N'} H => ?_⟩
  · have := sum_mk_eq_zero_of_isCut k hC hab hb1 hb' ![1, -1, -1] ![N (c + c'), N c, N c']
      (c := ![c + c', c, c']) (fun i => by fin_cases i <;> exact hN _)
      (by simp [Fin.sum_univ_three])
    rw [Fin.sum_univ_three] at this
    simpa [← sub_eq_add_neg, sub_eq_zero, sub_sub] using this
  · have := sum_mk_eq_zero_of_isCut k hC hab hb1 hb' ![1, -x] ![N (x • c), N c]
      (c := ![x • c, c]) (fun i => by fin_cases i <;> exact hN _) (by simp)
    simpa [← sub_eq_add_neg, sub_eq_zero] using this
  · simpa using (hN c).mk_eq k hC hab hb1 hb' H

/-- **The net of a cut net**, with a strand between two given angles. -/
theorem exists_ofTube (hC : IsUnitCentral C) (h0 : 0 < a) (hab : a < b) (hb : b < β)
    (hVW : IsBase V W β) :
    ∃ ψ : TensorCat.Tube.Hom k (lineObj (downLine V.points)) (lineObj (downLine W.points)) →ₗ[k]
      NetHom k V W, (∀ x, toTube k hC (ψ x) = x) ∧
        ∀ {X c N}, IsCut N a b X c → NetHom.mk k N ∈ LinearMap.range ψ := by
  classical
  have hb1 : b < a + 1 := by linarith [hVW.lt_one]
  choose ψ hψ using exists_ofCut k hC h0 hab hb hVW
  obtain ⟨x, hbx, hx⟩ := exists_between hb
  obtain ⟨y, hxy, hy⟩ := exists_between hx
  let Ψ : TensorCat.Tube.Hom k (lineObj (downLine V.points)) (lineObj (downLine W.points)) →ₗ[k]
      NetHom k V W := Submodule.liftQ _ (DirectSum.toModule k C _ ψ) (Submodule.span_le.2 (by
    rintro _ ⟨X, Y, φ, f, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, DirectSum.toModule_lof,
      DirectSum.toModule_lof, sub_eq_zero]
    obtain ⟨N, hX, hY⟩ := exists_slide k hC h0 hab hbx hxy hy hVW φ f
    obtain ⟨N', hN, hN'⟩ := exists_isCut_isCut k hC h0 hab hbx hxy hy hVW
      ((cutHom k Y Y V W).symm (f ≫ _ ◁ φ))
    have e := hψ X hX
    have e' := hψ Y hN
    rw [LinearEquiv.apply_symm_apply] at e e'
    rw [e, e', hY.mk_eq k hC hxy (by linarith [hVW.lt_one]) (hVW.of_lt (by linarith) hy) hN']))
  have hΨ : ∀ {X c N}, IsCut N a b X c →
      Ψ (TensorCat.Tube.mk k X (cutHom k X X V W c)) = NetHom.mk k N := fun {X c N} H =>
    (DirectSum.toModule_lof _ _ _).trans (hψ X H)
  refine ⟨Ψ, fun x => ?_, fun H => ⟨_, hΨ H⟩⟩
  induction x using TensorCat.Tube.Hom.induction_on with
  | zero => simp
  | mk X f =>
    obtain ⟨N, H, -⟩ := exists_isCut_isCut k hC h0 hab hbx hxy hy hVW ((cutHom k X X V W).symm f)
    have e := hΨ H
    have e' := H.toTube_eq k hC hab hb1 (hVW.of_lt (h0.trans hab) hb)
    rw [LinearEquiv.apply_symm_apply] at e e'
    rw [e, e']
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **Every morphism of the tube category is the class of exactly one combination of nets** on the
annulus, up to local relations. -/
theorem toTube_bijective (hC : IsUnitCentral C) :
    Function.Bijective (toTube (V := V) (W := W) k hC) := by
  obtain ⟨β, hVW⟩ := exists_isBase V W
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨l, rfl⟩ := Submodule.mkQ_surjective _ z
    choose B hB hbar using fun G : Net V W => G.exists_bar k hC le_rfl hVW.pos hVW
    have hfin := l.support.finite_toSet.biUnion fun G _ => hB G
    obtain ⟨a, ⟨ha0, haβ⟩, haB⟩ := ((Ioo_infinite hVW.pos).sdiff hfin).nonempty
    obtain ⟨b, ⟨hab, hbβ⟩, hbB⟩ := ((Ioo_infinite haβ).sdiff hfin).nonempty
    obtain ⟨ψ, hψ, hr⟩ := exists_ofTube k hC (a := a + (b - a) * (1 / 3))
      (b := a + (b - a) * (3 / 8)) (by linarith) (by linarith) (by linarith) hVW
    obtain ⟨x, hx⟩ : Submodule.mkQ _ l ∈ LinearMap.range ψ := by
      rw [← l.sum_single, Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun G hG => ?_
      obtain ⟨X, G', e, H⟩ := hbar G a b (fun h => haB (mem_biUnion hG h))
        (fun h => hbB (mem_biUnion hG h)) ha0 hab hbβ
      obtain ⟨c, hc⟩ := G'.exists_isCut H (hVW.of_lt (by linarith) (by linarith))
        (a := a + (b - a) * (1 / 3)) (b := a + (b - a) * (3 / 8)) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith [hVW.lt_one])
      rw [← Finsupp.smul_single_one, map_smul]
      exact Submodule.smul_mem _ _ (show NetHom.mk k G ∈ _ from e ▸ hr hc)
    rw [← hx, hψ] at hz
    rw [← hx, hz, map_zero]
  · obtain ⟨a, ha0, ha⟩ := exists_between hVW.pos
    obtain ⟨b, hab, hb⟩ := exists_between ha
    obtain ⟨ψ, hψ, -⟩ := exists_ofTube k hC ha0 hab hb hVW
    exact fun x => ⟨ψ x, hψ x⟩

end FurtherTheorems.AnnularNets
