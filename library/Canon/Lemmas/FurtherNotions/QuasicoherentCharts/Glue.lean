import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Qcqs
import Canon.Lemmas.FurtherNotions.QuasicoherentCharts.Hom

/-!
# Quasi-coherent sheaves are given on affine opens

On a scheme with a family of affine opens that covers it and is closed under intersection, modules
over the functions on the members whose restriction maps are localisations are the sections of a
quasi-coherent sheaf: each module gives a sheaf on the scheme, and these sheaves glue.

## Main results

* `QuasicoherentCharts.exists_isQuasicoherent`: such modules are the sections of a quasi-coherent
  sheaf.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

/-- Two localisations of a module at the powers of one element are isomorphic. -/
theorem exists_linearEquiv_of_localizing {R R' A B C : Type*} [CommRing R] [CommRing R']
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R' B] [AddCommGroup C] [Module R' C]
    {φ : R →+* R'} {g : R} (hg : IsUnit (φ g)) (hφ : ∀ a', ∃ (n : ℕ) (a : R), φ a = φ g ^ n * a')
    (f : A →ₛₗ[φ] B) (hf : ∀ b, ∃ (n : ℕ) (a : A), f a = φ g ^ n • b)
    (hf' : ∀ a, f a = 0 → ∃ n : ℕ, g ^ n • a = 0)
    (h : A →ₛₗ[φ] C) (hh : ∀ b, ∃ (n : ℕ) (a : A), h a = φ g ^ n • b)
    (hh' : ∀ a, h a = 0 → ∃ n : ℕ, g ^ n • a = 0) :
    ∃ ε : B ≃ₗ[R'] C, ∀ a, ε (f a) = h a := by
  let _ := Module.compHom B φ
  let _ := Module.compHom C φ
  let f' : A →ₗ[R] B := { f with map_smul' := f.map_smul' }
  let h' : A →ₗ[R] C := { h with map_smul' := h.map_smul' }
  have iB : IsLocalizedModule.Away g f' := .mk_of_addCommGroup
    ((Module.End.isUnit_iff _).2 (MulAction.bijective (β := B) hg.unit)) (fun b => by
      obtain ⟨n, a, e⟩ := hf b
      exact ⟨n, a, by rw [← map_pow] at e; exact e.symm⟩) hf'
  have iC : IsLocalizedModule.Away g h' := .mk_of_addCommGroup
    ((Module.End.isUnit_iff _).2 (MulAction.bijective (β := C) hg.unit)) (fun b => by
      obtain ⟨n, a, e⟩ := hh b
      exact ⟨n, a, by rw [← map_pow] at e; exact e.symm⟩) hh'
  let ε := IsLocalizedModule.linearEquiv (Submonoid.powers g) f' h'
  refine ⟨{ ε with map_smul' := fun a' b => ?_ },
    fun a => IsLocalizedModule.linearEquiv_apply _ _ _ a⟩
  obtain ⟨n, a, e⟩ := hφ a'
  have h1 : ε (φ a • b) = φ a • ε b := ε.map_smul a b
  have h2 : ε (φ (g ^ n) • a' • b) = φ (g ^ n) • ε (a' • b) := ε.map_smul (g ^ n) _
  rw [e, mul_smul, ← map_pow, h2, mul_smul] at h1
  exact ((hg.pow n).smul_left_cancel).1 (by rwa [map_pow] at h1)

namespace AlgebraicGeometry.Scheme.Modules.QuasicoherentCharts

variable {X : Scheme.{u}} {M N : X.Modules} {V : X.Opens}

/-- A linear map on the sections of a quasi-coherent sheaf over an affine open gives linear maps on
the sections over all smaller opens, compatible with the restrictions. -/
theorem exists_linearMap_of_le [M.IsQuasicoherent] (hV : IsAffineOpen V)
    (φ : Γ(M, V) →ₗ[Γ(X, V)] Γ(N, V)) :
    ∃ T : ∀ W : X.Opens, W ≤ V → (Γ(M, W) →ₗ[Γ(X, W)] Γ(N, W)),
      (∀ {W W' : X.Opens} (h : W ≤ V) (h' : W' ≤ W) x,
        N.res h' (T W h x) = T W' (h'.trans h) (M.res h' x)) ∧ T V le_rfl = φ := by
  let ψ : ∀ _ : Unit, Γ(M, V) →+ Γ(N, V) := fun _ => φ.toAddMonoidHom
  have hmono : Antitone fun _ : Unit => V := fun _ _ _ => le_rfl
  have hinf : ∀ k l : Unit, ∃ q, k ≤ q ∧ l ≤ q ∧ V ⊓ V ≤ V := fun k _ =>
    ⟨k, le_rfl, le_rfl, inf_le_left⟩
  have hsmul : ∀ (k : Unit) (a : Γ(X, V)) m, ψ k (a • m) = a • ψ k m := fun _ => φ.map_smul
  have hres : ∀ (k l : Unit) (_ : k ≤ l) m, N.res le_rfl (ψ k m) = ψ l (M.res le_rfl m) :=
    fun k l _ m => by rw [res_self, res_self]
  choose F hF using fun (W : X.Opens) (hW : W ≤ V) s =>
    exists_isImage (W := W) (fun _ => hV) hsmul hmono hinf hres (fun x hx => ⟨(), hW hx⟩) s
  have hu : ∀ {W : X.Opens} (hW : W ≤ V) {s : Γ(M, W)} {t}, IsImage ψ W s t → F W hW s = t :=
    fun hW _ _ h => (hF _ hW _).unique (fun _ => hV) hsmul hmono hinf hres h
  exact ⟨fun W hW =>
    { toFun := F W hW
      map_add' := fun s s' => hu hW ((hF _ hW s).add hsmul hmono hinf hres (hF _ hW s'))
      map_smul' := fun r s => hu hW ((hF _ hW s).smul (fun _ => hV) hsmul r) },
    fun h h' x => (hu _ ((hF _ h x).res h')).symm,
    LinearMap.ext fun m => hu le_rfl (isImage_self (φ := ψ) () m)⟩

/-- Such maps are determined by the one over the affine open. -/
theorem eq_of_linearMap_of_le [M.IsQuasicoherent] (hV : IsAffineOpen V)
    {T T' : ∀ W : X.Opens, W ≤ V → (Γ(M, W) →ₗ[Γ(X, W)] Γ(N, W))}
    (hT : ∀ {W W' : X.Opens} (h : W ≤ V) (h' : W' ≤ W) x,
      N.res h' (T W h x) = T W' (h'.trans h) (M.res h' x))
    (hT' : ∀ {W W' : X.Opens} (h : W ≤ V) (h' : W' ≤ W) x,
      N.res h' (T' W h x) = T' W' (h'.trans h) (M.res h' x))
    (h : ∀ x, T V le_rfl x = T' V le_rfl x) (W : X.Opens) (hW : W ≤ V) (x : Γ(M, W)) :
    T W hW x = T' W hW x := eq_of_res_eq fun p hp => by
  obtain ⟨c, hc, hpc⟩ := hV.exists_basicOpen_le ⟨p, hp⟩ (hW hp)
  obtain ⟨n, m, hm⟩ := exists_res_eq_fres_pow_smul hV c (M.res hc x)
  refine ⟨X.basicOpen c, hc, hpc, ((isUnit_fres (a := c) le_rfl).pow n).smul_left_cancel.1 ?_⟩
  rw [hT, hT', ← LinearMap.map_smul, ← LinearMap.map_smul, ← hm, ← hT le_rfl, ← hT' le_rfl, h]

section OfAffineOpen

variable (hV : IsAffineOpen V) (D : Type u) [AddCommGroup D] [Module Γ(X, V) D]

/-- The sheaf on a scheme of a module over the functions on an affine open. -/
def ofAffineOpen : X.Modules :=
  (pushforward hV.fromSpec).obj (tilde (ModuleCat.of Γ(X, V) D))

/-- The elements of the module as sections over the affine open. -/
def toAffineOpen : D →ₗ[Γ(X, V)] Γ(ofAffineOpen hV D, V) where
  toFun d := (tilde.toOpen (ModuleCat.of Γ(X, V) D) (hV.fromSpec ⁻¹ᵁ V)).hom d
  map_add' _ _ := map_add _ _ _
  map_smul' a d := by
    let ψ := (tilde.toOpen (ModuleCat.of Γ(X, V) D) (hV.fromSpec ⁻¹ᵁ V)).hom
    let x : Γ(tilde (ModuleCat.of Γ(X, V) D), hV.fromSpec ⁻¹ᵁ V) := ψ d
    have h : a • x = hV.fromSpec.app V a • x := by
      rw [smul_Spec_def, hV.fromSpec_app_self]
      rfl
    exact (ψ.map_smul a d).trans h

theorem bijective_toAffineOpen : Function.Bijective (toAffineOpen hV D) := by
  have h : ∀ U : (Spec Γ(X, V)).Opens, U = ⊤ →
      Function.Bijective (tilde.toOpen (ModuleCat.of Γ(X, V) D) U).hom := by
    rintro _ rfl
    exact ConcreteCategory.bijective_of_isIso (tilde.toOpen (ModuleCat.of Γ(X, V) D) ⊤)
  exact h _ hV.fromSpec_preimage_self

instance [QuasiSeparatedSpace X] : (ofAffineOpen hV D).IsQuasicoherent :=
  have : CompactSpace (Spec Γ(X, V)) := inferInstance
  isQuasicoherent_pushforward_obj hV.fromSpec

end OfAffineOpen

section Fractions

variable {U : X.Opens} (hV : IsAffineOpen V) {a : Γ(X, V)} (hU : X.basicOpen a = U) (h : U ≤ V)

include hU

theorem isUnit_fres_of_eq : IsUnit (X.fres h a) := by
  subst hU
  exact isUnit_fres le_rfl

include hV

theorem exists_fres_eq_pow_mul (b : Γ(X, U)) :
    ∃ (n : ℕ) (c : Γ(X, V)), X.fres h c = X.fres h a ^ n * b := by
  subst hU
  have := hV.isLocalization_basicOpen a
  obtain ⟨⟨c, ⟨_, n, rfl⟩⟩, hc⟩ := IsLocalization.surj (Submonoid.powers a) b
  have hc' : b * X.fres h (a ^ n) = X.fres h c := hc
  exact ⟨n, c, by rw [← hc', map_pow, mul_comm]⟩

theorem exists_res_eq_fres_pow_smul_of_eq [M.IsQuasicoherent] (s : Γ(M, U)) :
    ∃ (n : ℕ) (m : Γ(M, V)), M.res h m = X.fres h a ^ n • s := by
  subst hU
  exact exists_res_eq_fres_pow_smul hV a s

theorem exists_pow_smul_eq_zero_of_eq [M.IsQuasicoherent] (m : Γ(M, V)) (hm : M.res h m = 0) :
    ∃ n : ℕ, a ^ n • m = 0 := by
  subst hU
  exact (isLocalizingOn_of_isAffineOpen hV).exists_torsion a m hm

end Fractions

section Glue

variable {κ : Type u} [Preorder κ] {V : κ → X.Opens}
  (hV : ∀ k, IsAffineOpen (V k)) (hmono : ∀ {k l}, k ≤ l → V l ≤ V k)
  {D : κ → Type u} [∀ k, AddCommGroup (D k)] [∀ k, Module Γ(X, V k) (D k)]
  (r : ∀ {k l} (h : k ≤ l), D k →ₛₗ[X.fres (hmono h)] D l)
  (r_comp : ∀ {k l m} (h : k ≤ l) (h' : l ≤ m) (d : D k), r h' (r h d) = r (h.trans h') d)
  (g : ∀ {k l}, k ≤ l → Γ(X, V k)) (hg : ∀ {k l} (h : k ≤ l), X.basicOpen (g h) = V l)
  (lift : ∀ {k l} (h : k ≤ l) (d : D l), ∃ (n : ℕ) (e : D k),
    r h e = X.fres (hmono h) (g h) ^ n • d)
  (torsion : ∀ {k l} (h : k ≤ l) (d : D k), r h d = 0 → ∃ n : ℕ, g h ^ n • d = 0)

include lift torsion hg in
/-- The sections over a smaller member of the sheaf of the `k`-th module. -/
theorem exists_linearEquiv_ofAffineOpen [QuasiSeparatedSpace X] {k l} (h : k ≤ l) :
    ∃ ε : D l ≃ₗ[Γ(X, V l)] Γ(ofAffineOpen (hV k) (D k), V l),
      ∀ d, ε (r h d) =
        (ofAffineOpen (hV k) (D k)).res (hmono h) (toAffineOpen (hV k) (D k) d) :=
  exists_linearEquiv_of_localizing (isUnit_fres_of_eq (hg h) (hmono h))
    (exists_fres_eq_pow_mul (hV k) (hg h) (hmono h)) (r h) (lift h) (torsion h)
    { toFun d := (ofAffineOpen (hV k) (D k)).res (hmono h) (toAffineOpen (hV k) (D k) d)
      map_add' d e := by rw [map_add, res_add]
      map_smul' a d := by rw [LinearMap.map_smul, res_smul'] } (fun b => by
        obtain ⟨n, m, hm⟩ := exists_res_eq_fres_pow_smul_of_eq (hV k) (hg h) (hmono h) b
        obtain ⟨d, rfl⟩ := (bijective_toAffineOpen (hV k) (D k)).2 m
        exact ⟨n, d, hm⟩) fun d hd => by
      obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_of_eq (hV k) (hg h) (hmono h)
        (toAffineOpen (hV k) (D k) d) hd
      exact ⟨n, (bijective_toAffineOpen (hV k) (D k)).1 (by rw [LinearMap.map_smul, hn, map_zero])⟩

section Transition

variable {P : κ → X.Modules} [∀ k, (P k).IsQuasicoherent]
  (ε : ∀ {k l}, k ≤ l → (D l ≃ₗ[Γ(X, V l)] Γ(P k, V l)))
  (hε : ∀ {k l m} (h : k ≤ l) (h' : l ≤ m) (d : D l),
    (P k).res (hmono h') (ε h d) = ε (h.trans h') (r h' d))
  (hinf : ∀ k l, ∃ q, k ≤ q ∧ l ≤ q ∧ V k ⊓ V l ≤ V q)

include hV hε hg lift hinf in
/-- The maps from the `k`-th sheaf to the `l`-th one on the overlap. -/
theorem exists_transition (k l : κ) :
    ∃ T : ∀ W, W ≤ V k ⊓ V l → (Γ(P k, W) →ₗ[Γ(X, W)] Γ(P l, W)),
      (∀ {W W' : X.Opens} (h : W ≤ V k ⊓ V l) (h' : W' ≤ W) x,
        (P l).res h' (T W h x) = T W' (h'.trans h) ((P k).res h' x)) ∧
      ∀ t (hk : k ≤ t) (hl : l ≤ t) d,
        T (V t) (le_inf (hmono hk) (hmono hl)) (ε hk d) = ε hl d := by
  obtain ⟨q, hkq, hlq, hq⟩ := hinf k l
  obtain ⟨T, hT, hT0⟩ := exists_linearMap_of_le (hV q) ((ε hkq).symm ≪≫ₗ ε hlq).toLinearMap
  refine ⟨fun W hW => T W (hW.trans hq), fun _ _ => hT _ _, fun t hk hl d => ?_⟩
  obtain ⟨s, hts, hqs, hs⟩ := hinf t q
  have hle : V t ≤ V s := (le_inf le_rfl ((le_inf (hmono hk) (hmono hl)).trans hq)).trans hs
  refine res_injective_of_le (hmono hts) hle ?_
  rw [hT, hε hk hts, hε hl hts]
  generalize r hts d = d'
  obtain ⟨n, e, he⟩ := lift hqs d'
  refine ((isUnit_fres_of_eq (hg hqs) (hmono hqs)).pow n).smul_left_cancel.1 ?_
  rw [← LinearMap.map_smul, ← LinearEquiv.map_smul, ← LinearEquiv.map_smul, ← he,
    ← hε hkq hqs, ← hT le_rfl, hT0, ← hε hlq hqs]
  simp

include hV hε hg lift hinf in
/-- Quasi-coherent sheaves with the given sections glue. -/
theorem exists_isQuasicoherent_of_linearEquiv (hcov : ∀ x, ∃ k, x ∈ V k) :
    ∃ (M : X.Modules) (_ : M.IsQuasicoherent) (e : ∀ k, D k ≃ₗ[Γ(X, V k)] Γ(M, V k)),
      ∀ {k l} (h : k ≤ l) d, M.res (hmono h) (e k d) = e l (r h d) := by
  choose T hT hK using exists_transition hV hmono r g hg lift ε hε hinf
  have hr : ∀ k, (hV k).fromSpec.opensRange = V k := fun k => (hV k).opensRange_fromSpec
  let G : GlueData fun k => (hV k).fromSpec :=
    { obj := P
      map k l W hk hl := T k l W (le_inf (hk.trans_eq (hr k)) (hl.trans_eq (hr l)))
      map_res {k l W W'} hk hl h x := hT k l _ h x
      map_self {k W} hk x := by
        refine eq_of_linearMap_of_le (hV k) (T := fun W h => T k k W (le_inf h h))
          (T' := fun W _ => LinearMap.id) (fun h h' => hT k k _ h') (fun _ _ _ => rfl) (fun x => ?_)
          W (hk.trans_eq (hr k)) x
        obtain ⟨d, rfl⟩ := (ε (le_refl k)).surjective x
        exact hK k k k le_rfl le_rfl d
      map_map {k l m W} hk hl hm x := by
        rw [hr] at hk hl hm
        obtain ⟨q, hkq, hlq, hq⟩ := hinf k l
        obtain ⟨t, hqt, hmt, ht⟩ := hinf q m
        have hkt := hkq.trans hqt
        have hlt := hlq.trans hqt
        refine eq_of_linearMap_of_le (hV t)
          (T := fun W h => T l m W (h.trans (le_inf (hmono hlt) (hmono hmt))) ∘ₗ
            T k l W (h.trans (le_inf (hmono hkt) (hmono hlt))))
          (T' := fun W h => T k m W (h.trans (le_inf (hmono hkt) (hmono hmt))))
          (fun h h' x => ?_) (fun h h' => hT k m _ h') (fun x => ?_)
          W ((le_inf ((le_inf hk hl).trans hq) hm).trans ht) x
        · exact (hT l m _ h' _).trans (congrArg _ (hT k l _ h' x))
        · obtain ⟨d, rfl⟩ := (ε hkt).surjective x
          exact ((congrArg _ (hK k l t hkt hlt d)).trans (hK l m t hlt hmt d)).trans
            (hK k m t hkt hmt d).symm }
  have hle : ∀ {k l}, k ≤ l → V l ≤ (hV k).fromSpec.opensRange := fun {k l} h =>
    (hmono h).trans_eq (hr k).symm
  have hG : ∀ {k l} (h : k ≤ l) d, G.lift k (V l) (hle h) (ε h d) =
      G.lift l (V l) (hle le_rfl) (ε le_rfl d) := fun {k l} h d => by
    rw [← G.lift_proj (hle le_rfl) (G.lift k (V l) (hle h) (ε h d)), ← G.map_proj (hle h),
      G.proj_lift]
    exact congrArg _ (hK k l l h le_rfl d)
  refine ⟨G.glued, isQuasicoherent_of_isLocalizingOn _ V hV
    (eq_top_iff.2 fun x _ => Opens.mem_iSup.2 (hcov x)) fun k => ⟨fun a s => ?_, fun a s hs => ?_⟩,
    fun k => ε le_rfl ≪≫ₗ .ofLinearMap (G.lift k (V k) (hle le_rfl)) (G.proj k (V k) (hle le_rfl))
      (LinearMap.ext (G.lift_proj _)) (LinearMap.ext (G.proj_lift _)), fun {k l} h d => ?_⟩
  · have ha := (X.basicOpen_le a).trans (hle (le_refl k))
    obtain ⟨n, t, ht⟩ := exists_res_eq_fres_pow_smul (hV k) a (G.proj k _ ha s)
    refine ⟨n, G.lift k (V k) (hle le_rfl) t, ?_⟩
    rw [G.res_lift, ht, LinearMap.map_smul, G.lift_proj]
    rfl
  · obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_of_eq (hV k) rfl (X.basicOpen_le a)
      (G.proj k (V k) (hle le_rfl) s) (by rw [G.res_proj, hs, map_zero])
    refine ⟨n, ?_⟩
    rw [← G.lift_proj (hle le_rfl) (a ^ n • s), LinearMap.map_smul, hn, map_zero]
  · exact (G.res_lift (hle le_rfl) (hmono h) _).trans ((congrArg _ (hε le_rfl h d)).trans (hG h _))

end Transition

include hV r_comp hg lift torsion in
/-- **Quasi-coherent sheaves are given on affine opens.**  Modules over the functions on affine
opens that cover a scheme and are closed under intersection, with restriction maps that are
localisations, are the sections of a quasi-coherent sheaf. -/
theorem exists_isQuasicoherent (hinf : ∀ k l, ∃ q, k ≤ q ∧ l ≤ q ∧ V k ⊓ V l ≤ V q)
    (hcov : ∀ x, ∃ k, x ∈ V k) :
    ∃ (M : X.Modules) (_ : M.IsQuasicoherent) (e : ∀ k, D k ≃ₗ[Γ(X, V k)] Γ(M, V k)),
      ∀ {k l} (h : k ≤ l) d, M.res (hmono h) (e k d) = e l (r h d) := by
  have : QuasiSeparatedSpace X := Scheme.quasiSeparatedSpace_of_isOpenCover V
    (eq_top_iff.2 fun x _ => Opens.mem_iSup.2 (hcov x)) hV fun k l => by
      obtain ⟨q, hkq, hlq, hq⟩ := hinf k l
      have h : (V k ∩ V l : Set X) = V q :=
        congrArg SetLike.coe (hq.antisymm (le_inf (hmono hkq) (hmono hlq)))
      rw [h]
      exact (hV q).isCompact
  choose ε hε using fun {k l} h => exists_linearEquiv_ofAffineOpen (k := k) (l := l)
    hV hmono r g hg lift torsion h
  refine exists_isQuasicoherent_of_linearEquiv hV hmono r g hg lift ε (fun {k l m} h h' d => ?_)
    hinf hcov
  obtain ⟨n, e, he⟩ := lift h d
  refine (((isUnit_fres_of_eq (hg h) (hmono h)).pow n).map
    (X.fres (hmono h'))).smul_left_cancel.1 ?_
  rw [← res_smul', ← LinearEquiv.map_smul, ← LinearEquiv.map_smul, ← LinearMap.map_smulₛₗ, ← he,
    r_comp, hε, hε, res_res]

end Glue

end AlgebraicGeometry.Scheme.Modules.QuasicoherentCharts
