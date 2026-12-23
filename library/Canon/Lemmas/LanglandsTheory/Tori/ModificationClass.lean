import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPullback
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Generators
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.LineGenerators
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.DetPushforward.IdealPullback
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass

/-!
# Modifications of line bundles along an effective Cartier divisor

Let the ideal of `i : Z ⟶ Y` be a line bundle `I`.  Functions are determined off `Z`, so two line
bundles `L` and `M` that are isomorphic off `Z` in such a way that near each point of `Z` a
generator of `L` times `f ^ b` goes to a generator of `M` times `f ^ a`, for a local equation `f`,
have `L ⊗ I ^ b ≅ M ⊗ I ^ a`: a modification of position `a - b` is twisting by that multiple of
the divisor.

## Main results

* `LanglandsTheory.injective_app_of_range_eq_compl`: functions are determined off the divisor.
* `LanglandsTheory.mk_mul_pow_eq_of_modification`: the classes of a modification.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace LanglandsTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Z Y U : Scheme.{u}} {i : Z ⟶ Y} {j : U ⟶ Y}

/-- The class of a tensor power is the power of the class. -/
theorem exists_mk_tensorPower_eq_pow {N : Y.Modules} (hN : N.IsInvertible) :
    ∀ r : ℕ, ∃ h : (tensorPower N r).IsInvertible,
      Scheme.LineClass.mk (tensorPower N r) h = Scheme.LineClass.mk N hN ^ r
  | 0 => ⟨isInvertible_unit Y, (pow_zero _).symm⟩
  | r + 1 => by
    obtain ⟨h, e⟩ := exists_mk_tensorPower_eq_pow hN r
    exact ⟨h.tensorObj hN, by rw [pow_succ, ← e, Scheme.LineClass.mk_mul_mk]; rfl⟩

/-- Products with powers of sections restrict. -/
theorem res_tmul_powSection {L N : Y.Modules} {V W : Y.Opens} (h : W ≤ V) (l : Γ(L, V))
    (q : Γ(N, V)) (r : ℕ) :
    (tensorObj L (tensorPower N r)).res h (tmul l (powSection q r)) =
      tmul (L.res h l) (powSection (N.res h q) r) :=
  (res_tmul h l _).trans (congrArg (tmul (L.res h l)) (res_powSection h r))

/-- A local equation is a unit away from the divisor. -/
theorem isUnit_idealFun_of_preimage_eq_bot {V W : Y.Opens} {q : Γ(idealModule i, V)}
    (hq : IsGenerator (idealModule i) q) (h : W ≤ V) (hW : i ⁻¹ᵁ W = ⊥) :
    IsUnit (Y.presheaf.map (homOfLE h).op (idealFun i q)) := by
  have hzero : i.app W (1 : Γ(Y, W)) = 0 :=
    Z.sheaf.eq_of_locally_eq' (fun p : PEmpty.{u + 1} => p.elim) (i ⁻¹ᵁ W) (fun p => p.elim)
      (fun x hx => (hW.le hx : x ∈ (⊥ : Z.Opens)).elim) _ _ fun p => p.elim
  obtain ⟨a, ha⟩ := (mem_range_idealModuleι_app i (1 : Γ(Y, W))).2 hzero
  obtain ⟨r, hr⟩ := (hq W h).2 a
  exact IsUnit.of_mul_eq_one r (by
    rw [mul_comm, ← idealFun_smul_res h r q]
    exact (congrArg (idealFun i) hr).trans ha)

/-- The locus where a local equation is invertible misses the divisor. -/
theorem disjoint_basicOpen_idealFun {V : Y.Opens} (q : Γ(idealModule i, V)) :
    i ⁻¹ᵁ Y.basicOpen (idealFun i q) = ⊥ := by
  rw [Scheme.preimage_basicOpen, show i.app V (idealFun i q) = 0 from app_idealFun i q,
    Scheme.basicOpen_zero]

/-- **Functions are determined off an effective Cartier divisor.** -/
theorem injective_app_of_range_eq_compl (hI : (idealModule i).IsInvertible)
    (hj : Set.range j.base = (Set.range i.base)ᶜ) [IsOpenImmersion j] (W : Y.Opens) :
    Function.Injective (j.app W) := by
  refine (injective_iff_map_eq_zero _).2 fun r hr => ?_
  choose V hV q hq using hI.exists_isGenerator
  refine Y.sheaf.eq_of_locally_eq' (fun y : W => W ⊓ V y.1) W (fun _ => homOfLE inf_le_left)
    (fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hy, hV y⟩) r 0 fun y => ?_
  refine Y.sheaf.eq_of_locally_eq'
    (fun A : {A : Y.affineOpens // A.1 ≤ W ⊓ V y.1} => A.1.1) _ (fun A => homOfLE A.2)
    (fun z hz => by
      obtain ⟨A, hA, hzA, hle⟩ := Opens.isBasis_iff_nbhd.1 Y.isBasis_affineOpens hz
      exact Opens.mem_iSup.2 ⟨⟨⟨A, hA⟩, hle⟩, hzA⟩) _ _ fun A => ?_
  have hAW : A.1.1 ≤ W := A.2.trans inf_le_left
  have hAV : A.1.1 ≤ V y.1 := A.2.trans inf_le_right
  let f := Y.presheaf.map (homOfLE hAV).op (idealFun i (q y.1))
  let s := Y.presheaf.map (homOfLE hAW).op r
  have hle : Y.basicOpen f ≤ j.opensRange := fun z hz => by
    refine (hj.ge ?_ : z ∈ Set.range j.base)
    rintro ⟨t, rfl⟩
    refine ((disjoint_basicOpen_idealFun (q y.1)).le (?_ : t ∈ _) : t ∈ (⊥ : Z.Opens))
    rw [show Y.basicOpen f = A.1.1 ⊓ Y.basicOpen _ from Scheme.basicOpen_res _ _ _] at hz
    exact hz.2
  have hs : Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op s = 0 := by
    have : IsIso (j.app (Y.basicOpen f)) := j.isIso_app _ hle
    have hb := (ConcreteCategory.bijective_of_isIso (j.app (Y.basicOpen f))).1
    refine hb ?_
    rw [map_zero, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Category.assoc, ← Functor.map_comp]
    refine (ConcreteCategory.congr_hom (j.naturality _) r).trans ?_
    rw [ConcreteCategory.comp_apply, hr, map_zero]
  obtain ⟨n, hn⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact Y
    A.1.2.isCompact s f hs
  have key : ∀ n : ℕ, ∀ t : Γ(Y, A.1.1), f ^ n * t = 0 → t = 0 := by
    intro n
    induction n with
    | zero => exact fun t ht => by simpa using ht
    | succ n ih =>
      refine fun t ht => (hq y.1).eq_of_mul_idealFun_eq hAV ?_
      rw [zero_mul]
      exact ih _ (by rw [← mul_assoc]; rw [pow_succ] at ht; rw [mul_right_comm]; exact ht)
  rw [map_zero, map_zero]
  refine Eq.trans ?_ (key n s hn)
  exact (ConcreteCategory.congr_hom (Y.presheaf.map_comp _ _) r).symm

/-- An isomorphism takes generators to generators. -/
theorem isGenerator_app_of_iso {M N : Y.Modules} {V : Y.Opens} {m : Γ(M, V)}
    (hm : IsGenerator M m) (e : M ≅ N) : IsGenerator N (e.hom.app V m) := fun W hW => by
  have : IsIso (e.hom.app W) := Hom.isIso_iff_isIso_app.1 (Iso.isIso_hom e) W
  have key : (fun r : Γ(Y, W) => r • N.res hW (e.hom.app V m)) =
      e.hom.app W ∘ fun r : Γ(Y, W) => r • M.res hW m := funext fun r => by
    rw [Function.comp_apply, Hom.app_smul, res_app]
  rw [key]
  exact (ConcreteCategory.bijective_of_isIso (e.hom.app W)).comp (hm W hW)

/-- A section over an open in the image of an open immersion generates when its inverse image
does. -/
theorem isGenerator_of_pullbackSection [IsOpenImmersion j] {M : Y.Modules} {V : Y.Opens}
    (hV : V ≤ j.opensRange) {m : Γ(M, V)}
    (h : IsGenerator ((Scheme.Modules.pullback j).obj M)
      (pullbackSectionHom j M (le_refl (j ⁻¹ᵁ V)) m)) :
    IsGenerator M m := fun W hW => by
  have himg : j ''ᵁ (j ⁻¹ᵁ W) = W := (j.image_preimage_eq_opensRange_inf W).trans
    (inf_eq_right.2 (hW.trans hV))
  have hM := bijective_pullbackSection_of_isOpenImmersion j M (le_refl (j ⁻¹ᵁ W)) himg
  have : IsIso (j.app W) := j.isIso_app W (hW.trans hV)
  have hO := ConcreteCategory.bijective_of_isIso (j.app W)
  refine (hM.of_comp_iff' _).1 ?_
  have key : (pullbackSectionHom j M (le_refl (j ⁻¹ᵁ W)) ∘ fun r : Γ(Y, W) => r • M.res hW m) =
      (fun r : Γ(U, j ⁻¹ᵁ W) => r • ((Scheme.Modules.pullback j).obj M).res (j.preimage_mono hW)
        (pullbackSectionHom j M (le_refl (j ⁻¹ᵁ V)) m)) ∘ j.app W := funext fun r => by
    rw [Function.comp_apply, Function.comp_apply, pullbackSection_smul, pullbackSection_res,
      res_pullbackSection, Scheme.Hom.app_eq_appLE]
  rw [key]
  exact (h (j ⁻¹ᵁ W) (j.preimage_mono hW)).comp hO

/-- **The classes of a modification along a divisor.**  If `L` and `M` are isomorphic off the
divisor and near each of its points `f ^ b` times a generator of `L` goes to `f ^ a` times a
generator of `M`, then `L ⊗ I ^ b` and `M ⊗ I ^ a` have one class. -/
theorem mk_mul_pow_eq_of_modification (hI : (idealModule i).IsInvertible) [IsOpenImmersion j]
    (hj : Set.range j.base = (Set.range i.base)ᶜ) {L M : Y.Modules} (hL : L.IsInvertible)
    (hM : M.IsInvertible)
    (e : (Scheme.Modules.pullback j).obj L ≅ (Scheme.Modules.pullback j).obj M) {a b : ℕ}
    (hloc : ∀ y ∈ Set.range i.base, ∃ (V : Y.Opens) (l : Γ(L, V)) (m : Γ(M, V))
      (q : Γ(idealModule i, V)), y ∈ V ∧ IsGenerator L l ∧ IsGenerator M m ∧
        IsGenerator (idealModule i) q ∧
        e.hom.app (j ⁻¹ᵁ V) (pullbackSectionHom j L le_rfl (idealFun i q ^ b • l)) =
          pullbackSectionHom j M le_rfl (idealFun i q ^ a • m)) :
    Scheme.LineClass.mk L hL * Scheme.LineClass.mk _ hI ^ b =
      Scheme.LineClass.mk M hM * Scheme.LineClass.mk _ hI ^ a := by
  have hall : ∀ y, ∃ (V : Y.Opens) (l : Γ(L, V)) (m : Γ(M, V))
      (q : Γ(idealModule i, V)), y ∈ V ∧ IsGenerator L l ∧ IsGenerator M m ∧
        IsGenerator (idealModule i) q ∧
        e.hom.app (j ⁻¹ᵁ V) (pullbackSectionHom j L le_rfl (idealFun i q ^ b • l)) =
          pullbackSectionHom j M le_rfl (idealFun i q ^ a • m) := fun y => by
    by_cases hy : y ∈ Set.range i.base
    · exact hloc y hy
    obtain ⟨V₁, h₁, l, hl⟩ := hL.exists_isGenerator y
    obtain ⟨V₂, h₂, q, hq⟩ := hI.exists_isGenerator y
    let V := V₁ ⊓ V₂ ⊓ j.opensRange
    have hy' : y ∈ j.opensRange := (hj.ge hy : y ∈ Set.range j.base)
    have h₁' : V ≤ V₁ := inf_le_left.trans inf_le_left
    have h₂' : V ≤ V₂ := inf_le_left.trans inf_le_right
    have himg : j ''ᵁ (j ⁻¹ᵁ V) = V :=
      (j.image_preimage_eq_opensRange_inf V).trans (inf_eq_right.2 inf_le_right)
    have hbot : i ⁻¹ᵁ V = ⊥ := eq_bot_iff.2 fun t ht => (hj.le ht.2 ⟨t, rfl⟩).elim
    let f := idealFun i ((idealModule i).res h₂' q)
    obtain ⟨u, hu⟩ : IsUnit f := by
      have := isUnit_idealFun_of_preimage_eq_bot hq h₂' hbot
      rwa [← idealFun_res h₂' q] at this
    obtain ⟨m₀, hm₀⟩ := (bijective_pullbackSection_of_isOpenImmersion j M
      (le_refl (j ⁻¹ᵁ V)) himg).2
        (e.hom.app (j ⁻¹ᵁ V) (pullbackSectionHom j L le_rfl (f ^ b • L.res h₁' l)))
    have hgen : IsGenerator M ((↑(u ^ a)⁻¹ : Γ(Y, V)) • m₀) := by
      refine (isGenerator_of_pullbackSection inf_le_right ?_).smul (Units.isUnit _)
      rw [hm₀]
      exact isGenerator_app_of_iso
        (((hl.res h₁').smul (show IsUnit (f ^ b) from (hu ▸ u.isUnit : IsUnit f).pow b))
          |>.pullbackSection j hL.isQuasicoherent) e
    refine ⟨V, L.res h₁' l, _, _, ⟨⟨h₁, h₂⟩, hy'⟩, hl.res h₁', hgen, hq.res h₂', ?_⟩
    rw [← hm₀, smul_smul, show idealFun i ((idealModule i).res h₂' q) = (u : Γ(Y, V)) from hu.symm,
      ← Units.val_pow_eq_pow_val, Units.mul_inv, one_smul]
  choose V l m q hy hl hm hq he using hall
  have hcov : (⨆ y, V y) = ⊤ := top_le_iff.1 fun y _ => Opens.mem_iSup.2 ⟨y, hy y⟩
  obtain ⟨hIb, eb⟩ := exists_mk_tensorPower_eq_pow hI b
  obtain ⟨hIa, ea⟩ := exists_mk_tensorPower_eq_pow hI a
  rw [← eb, ← ea, Scheme.LineClass.mk_mul_mk, Scheme.LineClass.mk_mul_mk,
    Scheme.LineClass.mk_eq_mk_iff]
  refine ⟨(existsUnique_iso_of_generators hcov (fun y => (hl y).tmul ((hq y).powSection b))
    (fun y => (hm y).tmul ((hq y).powSection a)) ?_).choose⟩
  intro y z x hx
  let W := V y ⊓ V z
  obtain ⟨α, hα⟩ := (hl z W inf_le_right).2 (L.res inf_le_left (l y))
  obtain ⟨β, hβ⟩ := (hm z W inf_le_right).2 (M.res inf_le_left (m y))
  obtain ⟨c, hc⟩ := (hq z W inf_le_right).2 ((idealModule i).res inf_le_left (q y))
  dsimp only at hα hβ hc
  refine ⟨W, le_rfl, α * c ^ b, hx, ?_, ?_⟩
  · dsimp only
    rw [res_tmul_powSection, res_tmul_powSection, ← hα, ← hc, powSection_smul,
      smul_tmul_left, tmul_smul_right, smul_smul]
  have hab : α * c ^ b = β * c ^ a := by
    apply injective_app_of_range_eq_compl hI hj W
    let g := Y.presheaf.map (homOfLE (inf_le_right : W ≤ V z)).op (idealFun i (q z))
    have hg : Y.presheaf.map (homOfLE (inf_le_left : W ≤ V y)).op (idealFun i (q y)) = c * g := by
      rw [← idealFun_res, ← hc, idealFun_smul_res]
    have hu : IsUnit (j.app W g) := by
      have hbot : i ⁻¹ᵁ (W ⊓ j.opensRange) = ⊥ := eq_bot_iff.2 fun t ht =>
        (hj.le ht.2 ⟨t, rfl⟩).elim
      have h := (isUnit_idealFun_of_preimage_eq_bot (hq z)
        ((inf_le_left : W ⊓ j.opensRange ≤ W).trans inf_le_right) hbot).map
          (j.appLE (W ⊓ j.opensRange) (j ⁻¹ᵁ W) fun t ht => ⟨ht, t, rfl⟩).hom
      rwa [show j.app W g = j.appLE (W ⊓ j.opensRange) (j ⁻¹ᵁ W) (fun t ht => ⟨ht, t, rfl⟩)
          (Y.presheaf.map (homOfLE ((inf_le_left : W ⊓ j.opensRange ≤ W).trans inf_le_right)).op
            (idealFun i (q z))) by
        dsimp only [g]
        rw [Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
          Scheme.Hom.map_appLE, Scheme.Hom.map_appLE]]
    have hmove : ∀ (w : Y) (hw : W ≤ V w),
        e.hom.app (j ⁻¹ᵁ W) (pullbackSectionHom j L (le_refl (j ⁻¹ᵁ W))
            (Y.presheaf.map (homOfLE hw).op (idealFun i (q w)) ^ b • L.res hw (l w))) =
          pullbackSectionHom j M (le_refl (j ⁻¹ᵁ W))
            (Y.presheaf.map (homOfLE hw).op (idealFun i (q w)) ^ a • M.res hw (m w)) :=
      fun w hw => by
        have h := congrArg (((Scheme.Modules.pullback j).obj M).res (j.preimage_mono hw)) (he w)
        rw [res_app, res_pullbackSection, res_pullbackSection] at h
        rw [← map_pow, ← res_smul, pullbackSection_res, ← map_pow, ← res_smul,
          pullbackSection_res]
        exact h
    have hmz := ((hm z).res (inf_le_right : W ≤ V z)).pullbackSection j hM.isQuasicoherent
    refine (hu.pow a).mul_left_cancel ((hmz (j ⁻¹ᵁ W) le_rfl).1 ?_)
    simp only [res_self, ← map_pow, ← map_mul, Scheme.Hom.app_eq_appLE]
    have hey := hmove y inf_le_left
    rw [hg, ← hα, ← hβ, smul_smul, smul_smul,
      show (c * g) ^ b * α = (α * c ^ b) * g ^ b by rw [mul_pow]; ring,
      mul_smul (α * c ^ b), pullbackSection_smul, Hom.app_smul, hmove z inf_le_right,
      ← pullbackSection_smul, smul_smul] at hey
    refine Eq.trans ?_ (hey.trans ?_)
    · rw [← pullbackSection_smul]; congr 2; dsimp only [g]; ring
    · rw [← pullbackSection_smul]; congr 2; dsimp only [g]; ring
  dsimp only
  rw [hab, res_tmul_powSection, res_tmul_powSection, ← hβ, ← hc, powSection_smul,
    smul_tmul_left, tmul_smul_right, smul_smul]

end LanglandsTheory

end
