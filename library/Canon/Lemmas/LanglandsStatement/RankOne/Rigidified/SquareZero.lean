import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Functions free on one and an element of square zero

A ring which is free on `1` and an element of square zero over another stays so after a change
of rings, and for a map of schemes this property of the functions is local on the base.

## Main results

* `CommRingCat.bijective_squareZero_of_isPushout`: the change of rings.
* `AlgebraicGeometry.Scheme.bijective_squareZero_of_affine`: it suffices to treat affine opens.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite TrivSqZeroExt
open scoped DualNumber

namespace CommRingCat

/-- **A ring free on `1` and an element of square zero stays so in a pushout.** -/
theorem bijective_squareZero_of_isPushout {A B C P : CommRingCat.{u}} {a : A ⟶ B} {c : A ⟶ C}
    {b : B ⟶ P} {j : C ⟶ P} (H : IsPushout a c b j) (e : C) (he : e * e = 0)
    (hC : Function.Bijective fun z : A × A => c z.1 + c z.2 * e) :
    Function.Bijective fun z : B × B => b z.1 + b z.2 * j e := by
  let extend : ∀ {R T : CommRingCat.{u}} (f : R ⟶ T) (t : T), t * t = 0 → (R[ε] →+* T) :=
    fun f t ht => (DualNumber.lift
      ⟨(f.hom.toIntAlgHom, t), ht, fun _ => Commute.all _ _⟩).toRingHom
  have hext : ∀ {R T : CommRingCat.{u}} (f : R ⟶ T) (t : T) (ht : t * t = 0) (x : R[ε]),
      extend f t ht x = f x.fst + f x.snd * t := fun _ _ _ _ => rfl
  let e₀ : A[ε] ≃+* C := RingEquiv.ofBijective (extend c e he) hC
  let i : B ⟶ CommRingCat.of B[ε] := CommRingCat.ofHom (inlHom B B)
  let φC : C ⟶ CommRingCat.of B[ε] := CommRingCat.ofHom
    ((extend (a ≫ i) ε DualNumber.eps_mul_eps).comp e₀.symm.toRingHom)
  have hc : ∀ x : A, e₀.symm (c x) = inl x := fun x => e₀.injective <| by
    rw [RingEquiv.apply_symm_apply]
    exact ((hext c e he _).trans (by simp)).symm
  let φ : P ⟶ CommRingCat.of B[ε] := H.desc i φC (by
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    change i (a x) = extend (a ≫ i) ε DualNumber.eps_mul_eps (e₀.symm (c x))
    rw [hc, hext (a ≫ i) ε DualNumber.eps_mul_eps]
    simp [i])
  have hje : j e * j e = 0 := by rw [← map_mul, he, map_zero]
  let ψ : CommRingCat.of B[ε] ⟶ P := CommRingCat.ofHom (extend b (j e) hje)
  have hψ : ∀ x : B[ε], ψ x = b x.fst + b x.snd * j e := fun x => hext b (j e) hje x
  have hφe : φ (j e) = ε := by
    refine (ConcreteCategory.congr_hom (H.inr_desc i φC _) e).trans ?_
    change extend (a ≫ i) ε DualNumber.eps_mul_eps (e₀.symm e) = ε
    rw [show e₀.symm e = ε from e₀.injective ((e₀.apply_symm_apply e).trans
      ((hext c e he _).trans (by simp)).symm), hext (a ≫ i) ε DualNumber.eps_mul_eps]
    simp [i]
  have hφb : ∀ x : B, φ (b x) = inl x := fun x => ConcreteCategory.congr_hom (H.inl_desc i φC _) x
  have h₁ : ∀ x : B[ε], φ (ψ x) = x := fun x => by
    rw [hψ, map_add, map_mul, hφb, hφb, hφe]
    ext <;> simp
  have h₂ : φ ≫ ψ = 𝟙 P := by
    refine H.hom_ext ?_ ?_
    · rw [← Category.assoc, H.inl_desc, Category.comp_id]
      ext x
      change ψ (inl x) = b x
      simp [hψ]
    · rw [← Category.assoc, H.inr_desc, Category.comp_id]
      ext x
      obtain ⟨w, rfl⟩ := e₀.surjective x
      change ψ (extend (a ≫ i) ε DualNumber.eps_mul_eps (e₀.symm (e₀ w))) = j (extend c e he w)
      rw [RingEquiv.symm_apply_apply, hψ, hext (a ≫ i) ε DualNumber.eps_mul_eps, hext c e he,
        map_add j.hom, map_mul j.hom]
      refine Eq.trans ?_ (congrArg₂ (fun u v => u + v * j e)
        (ConcreteCategory.congr_hom H.w w.fst) (ConcreteCategory.congr_hom H.w w.snd))
      simp [i]
  exact ⟨fun z z' h => (Function.LeftInverse.injective h₁ : Function.Injective ψ)
      ((hψ z).trans (h.trans (hψ z').symm)),
    fun y => ⟨φ y, (hψ (φ y)).symm.trans (ConcreteCategory.congr_hom h₂ y)⟩⟩

end CommRingCat

namespace AlgebraicGeometry.Scheme

variable {N Y : Scheme.{u}} (p : N ⟶ Y) {O : Y.Opens} (g : Γ(N, p ⁻¹ᵁ O))

/-- **Being free on `1` and `g` is local on the base.** -/
theorem bijective_squareZero_of_affine
    (h : ∀ (W : Y.Opens) (_ : IsAffineOpen W) (hW : W ≤ O),
      Function.Bijective fun z : Γ(Y, W) × Γ(Y, W) => p.app W z.1 + p.app W z.2 *
        N.presheaf.map (homOfLE (p.preimage_mono hW)).op g)
    {W : Y.Opens} (hW : W ≤ O) :
    Function.Bijective fun z : Γ(Y, W) × Γ(Y, W) => p.app W z.1 + p.app W z.2 *
      N.presheaf.map (homOfLE (p.preimage_mono hW)).op g := by
  let F : ∀ W : Y.Opens, W ≤ O → Γ(Y, W) × Γ(Y, W) → Γ(N, p ⁻¹ᵁ W) := fun W hW z =>
    p.app W z.1 + p.app W z.2 * N.presheaf.map (homOfLE (p.preimage_mono hW)).op g
  have hres : ∀ {V W : Y.Opens} (hW : W ≤ O) (hV : V ≤ W) (z : Γ(Y, W) × Γ(Y, W)),
      N.presheaf.map (homOfLE (p.preimage_mono hV)).op (F W hW z) =
        F V (hV.trans hW)
          (Y.presheaf.map (homOfLE hV).op z.1, Y.presheaf.map (homOfLE hV).op z.2) := by
    intro V W hW hV z
    have hn : ∀ a : Γ(Y, W), p.app V (Y.presheaf.map (homOfLE hV).op a) =
        N.presheaf.map (homOfLE (p.preimage_mono hV)).op (p.app W a) := fun a =>
      ConcreteCategory.congr_hom (p.naturality (homOfLE hV).op) a
    simp only [F, map_add, map_mul, hn, ← CategoryTheory.comp_apply, ← Functor.map_comp]
    rfl
  obtain ⟨B, hB, rfl⟩ := (Opens.isBasis_iff_cover.1 Y.isBasis_affineOpens) W
  have hBW : ∀ V : B, (V : Y.Opens) ≤ sSup B := fun V => le_sSup V.2
  have hcov : (sSup B : Y.Opens) ≤ ⨆ V : B, (V : Y.Opens) := (sSup_eq_iSup' B).le
  let OY : TopCat.Sheaf CommRingCat.{u} Y := ⟨Y.presheaf, Y.IsSheaf⟩
  have hinj : ∀ (W : Y.Opens) (hW : W ≤ O), Function.Injective (F W hW) := by
    intro W hW z z' hz
    obtain ⟨B', hB', rfl⟩ := (Opens.isBasis_iff_cover.1 Y.isBasis_affineOpens) W
    have key : ∀ V : B', (Y.presheaf.map (homOfLE (le_sSup V.2)).op z.1,
          Y.presheaf.map (homOfLE (le_sSup V.2)).op z.2) =
        (Y.presheaf.map (homOfLE (le_sSup V.2)).op z'.1,
          Y.presheaf.map (homOfLE (le_sSup V.2)).op z'.2) := fun V =>
      (h V (hB' V.2) ((le_sSup V.2).trans hW)).1
        ((hres hW (le_sSup V.2) z).symm.trans ((congrArg _ hz).trans (hres hW (le_sSup V.2) z')))
    exact Prod.ext
      (OY.eq_of_locally_eq' (fun V : B' => (V : Y.Opens)) _ (fun V => homOfLE (le_sSup V.2))
        (sSup_eq_iSup' B').le z.1 z'.1 fun V => congrArg Prod.fst (key V))
      (OY.eq_of_locally_eq' (fun V : B' => (V : Y.Opens)) _ (fun V => homOfLE (le_sSup V.2))
        (sSup_eq_iSup' B').le z.2 z'.2 fun V => congrArg Prod.snd (key V))
  refine ⟨hinj _ hW, fun x => ?_⟩
  choose z hz using fun V : B => (h V (hB V.2) ((hBW V).trans hW)).2
    (N.presheaf.map (homOfLE (p.preimage_mono (hBW V))).op x)
  have hcompat : ∀ V V' : B,
      ((Y.presheaf.map (homOfLE (inf_le_left : (V : Y.Opens) ⊓ V' ≤ V)).op (z V).1,
        Y.presheaf.map (homOfLE (inf_le_left : (V : Y.Opens) ⊓ V' ≤ V)).op (z V).2) :
        Γ(Y, (V : Y.Opens) ⊓ V') × Γ(Y, (V : Y.Opens) ⊓ V')) =
      (Y.presheaf.map (homOfLE (inf_le_right : (V : Y.Opens) ⊓ V' ≤ V')).op (z V').1,
        Y.presheaf.map (homOfLE (inf_le_right : (V : Y.Opens) ⊓ V' ≤ V')).op (z V').2) := by
    intro V V'
    refine hinj _ (inf_le_left.trans ((hBW V).trans hW)) ?_
    refine ((hres ((hBW V).trans hW) inf_le_left (z V)).symm.trans ?_).trans
      (hres ((hBW V').trans hW) inf_le_right (z V'))
    dsimp only [F] at hz ⊢
    rw [hz, hz, ← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply,
      ← Functor.map_comp, ← Functor.map_comp]
    rfl
  obtain ⟨s₁, hs₁, -⟩ := OY.existsUnique_gluing' (fun V : B => (V : Y.Opens)) _
    (fun V => homOfLE (hBW V)) hcov (fun V => (z V).1)
    fun V V' => congrArg Prod.fst (hcompat V V')
  obtain ⟨s₂, hs₂, -⟩ := OY.existsUnique_gluing' (fun V : B => (V : Y.Opens)) _
    (fun V => homOfLE (hBW V)) hcov (fun V => (z V).2)
    fun V V' => congrArg Prod.snd (hcompat V V')
  refine ⟨(s₁, s₂), TopCat.Sheaf.eq_of_locally_eq'
    (⟨N.presheaf, N.IsSheaf⟩ : TopCat.Sheaf CommRingCat.{u} N)
    (fun V : B => p ⁻¹ᵁ (V : Y.Opens)) _ (fun V => homOfLE (p.preimage_mono (hBW V)))
    (fun y hy => ?_) _ _ fun V => ?_⟩
  · obtain ⟨V, hV⟩ := Opens.mem_iSup.1 (hcov hy)
    exact Opens.mem_iSup.2 ⟨V, hV⟩
  · exact (hres hW (hBW V) (s₁, s₂)).trans
      ((congrArg (F V ((hBW V).trans hW)) (Prod.ext (hs₁ V) (hs₂ V))).trans (hz V))

end AlgebraicGeometry.Scheme

end
