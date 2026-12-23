import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiGlue

/-!
# Maps from a quasi-coherent sheaf are given on affine opens

On a scheme with a family of affine opens that covers it and is closed under intersection, a map
from a quasi-coherent sheaf of modules to a sheaf of modules is the same as a family of linear maps
on the sections over the members that commute with the restrictions: near a point a section is a
fraction of one over a member, and the image of the fraction is the fraction of the image.

## Main results

* `QuasicoherentCharts.existsUnique_hom`: such a family comes from exactly one map of sheaves.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- The restriction of functions to a smaller open. -/
def fres (X : Scheme.{u}) {U V : X.Opens} (h : U ≤ V) : Γ(X, V) →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE h).op).hom

theorem fres_fres (X : Scheme.{u}) {U V W : X.Opens} (h : U ≤ V) (k : V ≤ W) (a : Γ(X, W)) :
    X.fres h (X.fres k a) = X.fres (h.trans k) a := by
  simp only [fres, ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

@[simp]
theorem fres_self (X : Scheme.{u}) {U : X.Opens} (a : Γ(X, U)) : X.fres le_rfl a = a := by
  simp [fres]

namespace Modules.QuasicoherentCharts

variable {X : Scheme.{u}} {M N : X.Modules} {U V W : X.Opens}

theorem res_smul' (h : U ≤ V) (a : Γ(X, V)) (m : Γ(M, V)) :
    M.res h (a • m) = X.fres h a • M.res h m :=
  res_smul h a m

theorem res_sub (h : U ≤ V) (m m' : Γ(M, V)) : M.res h (m - m') = M.res h m - M.res h m' :=
  map_sub _ _ _

theorem app_res (f : M ⟶ N) (h : U ≤ V) (m : Γ(M, V)) :
    f.app U (M.res h m) = N.res h (f.app V m) :=
  congr($(f.mapPresheaf.naturality (homOfLE h).op) m)

/-- Sections that agree near every point are equal. -/
theorem eq_of_res_eq {t t' : Γ(M, W)}
    (h : ∀ x ∈ W, ∃ (W' : X.Opens) (hW : W' ≤ W), x ∈ W' ∧ M.res hW t = M.res hW t') :
    t = t' := by
  choose W' hW hx hr using h
  exact TopCat.Sheaf.eq_of_locally_eq' ⟨_, M.isSheaf⟩ (fun x : W => W' x x.2) W
    (fun x => homOfLE (hW x x.2)) (fun x hx' => Opens.mem_iSup.2 ⟨⟨x, hx'⟩, hx x hx'⟩) _ _
    fun x => hr x x.2

/-- Sections near all points that agree on the overlaps come from one section. -/
theorem exists_res_eq {W' : W → X.Opens} (hW : ∀ x, W' x ≤ W) (hx : ∀ x : W, (x : X) ∈ W' x)
    (t : ∀ x, Γ(M, W' x))
    (h : ∀ x y, M.res (inf_le_left : W' x ⊓ W' y ≤ W' x) (t x) = M.res inf_le_right (t y)) :
    ∃ s : Γ(M, W), ∀ x, M.res (hW x) s = t x :=
  (TopCat.Sheaf.existsUnique_gluing' ⟨_, M.isSheaf⟩ W' W (fun x => homOfLE (hW x))
    (fun x hx' => Opens.mem_iSup.2 ⟨⟨x, hx'⟩, hx _⟩) t h).exists

/-- Functions are units on their basic opens. -/
theorem isUnit_fres {a : Γ(X, V)} (h : U ≤ X.basicOpen a) :
    IsUnit (X.fres (h.trans (X.basicOpen_le a)) a) := by
  rw [← fres_fres X h (X.basicOpen_le a)]
  exact (RingedSpace.isUnit_res_basicOpen _ a).map _

/-- Sections of a quasi-coherent sheaf over a basic open of an affine open are fractions. -/
theorem exists_res_eq_fres_pow_smul [M.IsQuasicoherent] (hV : IsAffineOpen V) (a : Γ(X, V))
    (s : Γ(M, X.basicOpen a)) : ∃ (n : ℕ) (m : Γ(M, V)),
      M.res (X.basicOpen_le a) m = X.fres (X.basicOpen_le a) a ^ n • s :=
  (isLocalizingOn_of_isAffineOpen hV).exists_lift a s

/-- Maps from a quasi-coherent sheaf agree if they do so on the sections over affine opens that
cover the scheme. -/
theorem hom_ext_of_app [M.IsQuasicoherent] {κ : Type*} {V : κ → X.Opens}
    (hV : ∀ k, IsAffineOpen (V k)) (hcov : ∀ x, ∃ k, x ∈ V k) {f g : M ⟶ N}
    (h : ∀ k m, f.app (V k) m = g.app (V k) m) : f = g := hom_ext _ _ fun W => by
  ext s
  refine eq_of_res_eq fun x hx => ?_
  obtain ⟨k, hk⟩ := hcov x
  obtain ⟨c, hc, hxc⟩ := (hV k).exists_basicOpen_le ⟨x, hx⟩ hk
  obtain ⟨n, m, hm⟩ := exists_res_eq_fres_pow_smul (hV k) c (M.res hc s)
  refine ⟨X.basicOpen c, hc, hxc, ((isUnit_fres (a := c) le_rfl).pow n).smul_left_cancel.1 ?_⟩
  rw [← app_res, ← app_res, ← Hom.app_smul, ← Hom.app_smul, ← hm, app_res, app_res, h]

section Hom

variable {κ : Type*} {V : κ → X.Opens} (φ : ∀ k, Γ(M, V k) →+ Γ(N, V k))

/-- A section of `N` is near every point the image, by additive maps on the sections over some
opens, of a section of `M`, up to functions that are invertible there. -/
def IsImage (W : X.Opens) (s : Γ(M, W)) (t : Γ(N, W)) : Prop :=
  ∀ x ∈ W, ∃ (k : κ) (a : Γ(X, V k)) (m : Γ(M, V k)) (W' : X.Opens) (hW : W' ≤ W) (hk : W' ≤ V k),
    x ∈ W' ∧ IsUnit (X.fres hk a) ∧
      M.res hk m = X.fres hk a • M.res hW s ∧ N.res hk (φ k m) = X.fres hk a • N.res hW t

variable {φ}

theorem isImage_self (k : κ) (m : Γ(M, V k)) : IsImage φ (V k) m (φ k m) := fun x hx =>
  ⟨k, 1, m, V k, le_rfl, le_rfl, hx, by simp, by simp, by simp⟩

theorem IsImage.res {s : Γ(M, W)} {t : Γ(N, W)} (h : IsImage φ W s t) (hU : U ≤ W) :
    IsImage φ U (M.res hU s) (N.res hU t) := fun x hx => by
  obtain ⟨k, a, m, W', hW, hk, hxW, hu, h₁, h₂⟩ := h x (hU hx)
  refine ⟨k, a, m, W' ⊓ U, inf_le_right, inf_le_left.trans hk, ⟨hxW, hx⟩, ?_, ?_, ?_⟩
  · rw [← fres_fres X inf_le_left hk]
    exact hu.map _
  · rw [← res_res hk inf_le_left, h₁, res_smul', fres_fres, res_res, res_res]
  · rw [← res_res hk inf_le_left, h₂, res_smul', fres_fres, res_res, res_res]

theorem IsImage.of_res {s : Γ(M, W)} {t : Γ(N, W)} (h : ∀ x ∈ W, ∃ (W' : X.Opens) (hW : W' ≤ W),
    x ∈ W' ∧ IsImage φ W' (M.res hW s) (N.res hW t)) : IsImage φ W s t := fun x hx => by
  obtain ⟨W', hW, hxW, h'⟩ := h x hx
  obtain ⟨k, a, m, W₁, hW₁, hk, hx₁, hu, h₁, h₂⟩ := h' x hxW
  exact ⟨k, a, m, W₁, hW₁.trans hW, hk, hx₁, hu, by rw [h₁, res_res], by rw [h₂, res_res]⟩

variable (hV : ∀ k, IsAffineOpen (V k)) (hsmul : ∀ k (a : Γ(X, V k)) m, φ k (a • m) = a • φ k m)

include hV hsmul in
theorem IsImage.smul {s : Γ(M, W)} {t : Γ(N, W)} (h : IsImage φ W s t) (r : Γ(X, W)) :
    IsImage φ W (r • s) (r • t) := fun x hx => by
  obtain ⟨k, a, m, W₁, hW₁, hk, hx₁, hu, h₁, h₂⟩ := h x hx
  obtain ⟨c, hc, hxc⟩ := (hV k).exists_basicOpen_le ⟨x, hx₁⟩ (hk hx₁)
  have := (hV k).isLocalization_basicOpen c
  obtain ⟨⟨r', ⟨_, n, rfl⟩⟩, hr⟩ :=
    IsLocalization.surj (Submonoid.powers c) (X.fres (hc.trans hW₁) r)
  have hr' : X.fres (hc.trans hW₁) r * X.fres (X.basicOpen_le c) (c ^ n) =
    X.fres (X.basicOpen_le c) r' := hr
  have hcu : IsUnit (X.fres (X.basicOpen_le c) (c ^ n)) := by
    rw [map_pow]
    exact (isUnit_fres le_rfl).pow n
  refine ⟨k, c ^ n * a, r' • m, X.basicOpen c, hc.trans hW₁, X.basicOpen_le c, hxc, ?_, ?_, ?_⟩
  · rw [map_mul]
    refine hcu.mul ?_
    rw [← fres_fres X hc hk]
    exact hu.map _
  · rw [res_smul', ← hr', ← res_res hk hc, h₁, res_smul', res_res, fres_fres, smul_smul, res_smul',
      smul_smul, map_mul]
    congr 1
    ring
  · rw [hsmul, res_smul', ← hr', ← res_res hk hc, h₂, res_smul', res_res, fres_fres, smul_smul,
      res_smul', smul_smul, map_mul]
    congr 1
    ring

variable [Preorder κ] (hmono : Antitone V) (hinf : ∀ k l, ∃ q, k ≤ q ∧ l ≤ q ∧ V k ⊓ V l ≤ V q)
  (hres : ∀ k l (h : k ≤ l) m, N.res (hmono h) (φ k m) = φ l (M.res (hmono h) m))

include hinf hsmul hres in
theorem IsImage.add {s s' : Γ(M, W)} {t t' : Γ(N, W)} (h : IsImage φ W s t)
    (h' : IsImage φ W s' t') : IsImage φ W (s + s') (t + t') := fun x hx => by
  obtain ⟨k, a, m, W₁, hW₁, hk, hx₁, hu, h₁, h₂⟩ := h x hx
  obtain ⟨l, b, m', W₂, hW₂, hl, hx₂, hu', h₁', h₂'⟩ := h' x hx
  obtain ⟨q, hkq, hlq, hq⟩ := hinf k l
  have hqk := hmono hkq
  have hql := hmono hlq
  have hW : W₁ ⊓ W₂ ≤ V q := (inf_le_inf hk hl).trans hq
  refine ⟨q, X.fres hqk a * X.fres hql b, X.fres hql b • M.res hqk m + X.fres hqk a • M.res hql m',
    W₁ ⊓ W₂, inf_le_left.trans hW₁, hW, ⟨hx₁, hx₂⟩, ?_, ?_, ?_⟩
  · rw [map_mul, fres_fres, fres_fres, ← fres_fres X inf_le_left hk, ← fres_fres X inf_le_right hl]
    exact (hu.map _).mul (hu'.map _)
  · rw [res_add, res_smul', res_smul', res_res, res_res, map_mul, fres_fres, fres_fres,
      ← res_res hk inf_le_left, ← res_res hl inf_le_right, h₁, h₁', res_smul', res_smul', fres_fres,
      fres_fres, res_res, res_res, res_add, smul_add, smul_smul, smul_smul, mul_comm (X.fres _ b)]
  · rw [map_add, hsmul, hsmul, ← hres _ _ hkq, ← hres _ _ hlq, res_add, res_smul', res_smul',
      res_res, res_res, map_mul, fres_fres, fres_fres, ← res_res hk inf_le_left,
      ← res_res hl inf_le_right, h₂, h₂', res_smul', res_smul', fres_fres, fres_fres, res_res,
      res_res, res_add, smul_add, smul_smul, smul_smul, mul_comm (X.fres _ b)]

include hV hsmul hinf hres in
/-- The image of a section is unique. -/
theorem IsImage.unique [M.IsQuasicoherent] {s : Γ(M, W)} {t t' : Γ(N, W)} (h : IsImage φ W s t)
    (h' : IsImage φ W s t') : t = t' := eq_of_res_eq fun x hx => by
  obtain ⟨k, a, m, W₁, hW₁, hk, hx₁, hu, h₁, h₂⟩ := h x hx
  obtain ⟨l, b, m', W₂, hW₂, hl, hx₂, hu', h₁', h₂'⟩ := h' x hx
  obtain ⟨q, hkq, hlq, hq⟩ := hinf k l
  have hqk := hmono hkq
  have hql := hmono hlq
  obtain ⟨c, hc, hxc⟩ := (hV q).exists_basicOpen_le (V := W₁ ⊓ W₂) ⟨x, hx₁, hx₂⟩
    (hq ⟨hk hx₁, hl hx₂⟩)
  have hc₁ : X.basicOpen c ≤ W₁ := hc.trans inf_le_left
  have hc₂ : X.basicOpen c ≤ W₂ := hc.trans inf_le_right
  obtain ⟨n, hn⟩ := (isLocalizingOn_of_isAffineOpen (hV q)).exists_torsion c
    (X.fres hql b • M.res hqk m - X.fres hqk a • M.res hql m') (by
      rw [res_sub, res_smul', res_smul', res_res, res_res, fres_fres, fres_fres, sub_eq_zero,
        ← res_res hk hc₁, ← res_res hl hc₂, h₁, h₁', res_smul', res_smul', res_res, res_res,
        fres_fres, fres_fres, smul_smul, smul_smul, mul_comm])
  refine ⟨X.basicOpen c, hc₁.trans hW₁, hxc, ?_⟩
  have h0 := congrArg (N.res (X.basicOpen_le c)) (congrArg (φ q) hn)
  rw [hsmul, map_sub, hsmul, hsmul, ← hres _ _ hkq, ← hres _ _ hlq, map_zero, res_zero, res_smul',
    map_pow, ((isUnit_fres le_rfl).pow n).smul_eq_zero, res_sub, res_smul', res_smul', res_res,
    res_res, fres_fres, fres_fres, sub_eq_zero, ← res_res hk hc₁, ← res_res hl hc₂, h₂, h₂',
    res_smul', res_smul', res_res, res_res, fres_fres, fres_fres, smul_smul, smul_smul,
    mul_comm] at h0
  refine IsUnit.smul_left_cancel ?_ |>.1 h0
  rw [← fres_fres X hc₁ hk, ← fres_fres X hc₂ hl]
  exact (hu.map _).mul (hu'.map _)

include hV hsmul hinf hres in
/-- Every section of a quasi-coherent sheaf has an image. -/
theorem exists_isImage [M.IsQuasicoherent] (hcov : ∀ x ∈ W, ∃ k, x ∈ V k) (s : Γ(M, W)) :
    ∃ t, IsImage φ W s t := by
  have h : ∀ x : W, ∃ (W' : X.Opens) (hW : W' ≤ W) (t : Γ(N, W')), (x : X) ∈ W' ∧
      IsImage φ W' (M.res hW s) t := fun x => by
    obtain ⟨k, hk⟩ := hcov x x.2
    obtain ⟨c, hc, hxc⟩ := (hV k).exists_basicOpen_le x hk
    obtain ⟨n, m, hm⟩ := exists_res_eq_fres_pow_smul (hV k) c (M.res hc s)
    have hu : IsUnit (X.fres (X.basicOpen_le c) c ^ n) := (isUnit_fres le_rfl).pow n
    refine ⟨X.basicOpen c, hc, hu.unit⁻¹ • N.res (X.basicOpen_le c) (φ k m), hxc, fun y hy =>
      ⟨k, c ^ n, m, X.basicOpen c, le_rfl, X.basicOpen_le c, hy, ?_, ?_, ?_⟩⟩
    · rwa [map_pow]
    · rw [map_pow, hm, res_self]
    · rw [map_pow, res_self]
      exact (smul_inv_smul hu.unit _).symm
  choose W' hW t hx ht using h
  obtain ⟨t₀, ht₀⟩ := exists_res_eq hW hx t fun x y => by
    have h₁ := (ht x).res (inf_le_left : W' x ⊓ W' y ≤ W' x)
    have h₂ := (ht y).res (inf_le_right : W' x ⊓ W' y ≤ W' y)
    rw [res_res] at h₁ h₂
    exact h₁.unique hV hsmul hmono hinf hres h₂
  exact ⟨t₀, .of_res fun x hx' => ⟨W' ⟨x, hx'⟩, hW _, hx _, by rw [ht₀]; exact ht _⟩⟩

include hV hsmul hinf hres in
/-- **Maps from a quasi-coherent sheaf are given on affine opens.**  Linear maps on the sections
over affine opens that cover a scheme and are closed under intersection, compatible with the
restrictions, come from exactly one map of sheaves. -/
theorem existsUnique_hom [M.IsQuasicoherent] (hcov : ∀ x : X, ∃ k, x ∈ V k) :
    ∃! f : M ⟶ N, ∀ k m, f.app (V k) m = φ k m := by
  choose F hF using fun W s => exists_isImage (W := W) hV hsmul hmono hinf hres
    (fun x _ => hcov x) s
  have hu : ∀ {W : X.Opens} {s : Γ(M, W)} {t}, IsImage φ W s t → F W s = t := fun h =>
    (hF _ _).unique hV hsmul hmono hinf hres h
  have hadd : ∀ {W : X.Opens} (s s' : Γ(M, W)), F W (s + s') = F W s + F W s' := fun s s' =>
    hu ((hF _ s).add hsmul hmono hinf hres (hF _ s'))
  let f : M.presheaf ⟶ N.presheaf :=
    { app := fun W => AddCommGrpCat.ofHom (AddMonoidHom.mk' (F W.unop) hadd)
      naturality := fun W W' i => by
        ext s
        exact hu ((hF _ s).res i.unop.le) }
  refine ⟨⟨PresheafOfModules.homMk f fun W r m => hu ((hF _ m).smul hV hsmul r)⟩,
    fun k m => hu (isImage_self k m), fun g hg => hom_ext_of_app hV hcov fun k m =>
      (hg k m).trans (hu (isImage_self k m)).symm⟩

end Hom

end Modules.QuasicoherentCharts

end AlgebraicGeometry.Scheme
