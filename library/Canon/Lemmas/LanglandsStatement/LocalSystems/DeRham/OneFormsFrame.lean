import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.ComparisonFrame
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Exact

/-!
# Frames of the one-forms with values in an associated bundle

Let `δ` be a section of `p : N ⟶ Y` and `c : E' ⟶ δ_* E` a map of modules carrying a frame of
`E'` to one of `E`.  Where the functions vanishing on `δ` are free on one generator `g`, the
sections killed by `c` form a module on `Y` with frame `g` times the frame of `E'`.  For an
associated bundle this gives a frame of its one-forms.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_frame_sectionKernel`.
* `AlgebraicGeometry.SchemeTorsor.exists_frame_bundleKernel`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.CurveBridge (IsFrame frameMap)

namespace AlgebraicGeometry.Scheme.Modules

variable {Y N : Scheme.{u}} {p : N ⟶ Y} {δ : Y ⟶ N} {E : Y.Modules} {E' : N.Modules}
  (c : E' ⟶ (pushforward δ).obj E)

/-- The sections of `E'` killed by `c`, as a module on the base. -/
@[reducible] def sectionKernel (p : N ⟶ Y) : Y.Modules :=
  kernel ((pushforward p).map c)

/-- The opens of the base in their preimages on the section. -/
theorem le_section_preimage (hδ : δ ≫ p = 𝟙 Y) (V : Y.Opens) : V ≤ δ ⁻¹ᵁ p ⁻¹ᵁ V := by
  rw [← Scheme.Hom.comp_preimage, hδ]
  exact le_rfl

/-- The values of a map to a pushforward, restricted to an open of the base. -/
def valueAt {U : N.Opens} {V : Y.Opens} (h : V ≤ δ ⁻¹ᵁ U) : Γ(E', U) →+ Γ(E, V) :=
  (E.presheaf.map (homOfLE h).op).hom.comp (c.app U).hom

/-- The values are semilinear. -/
theorem valueAt_smul {U : N.Opens} {V : Y.Opens} (h : V ≤ δ ⁻¹ᵁ U) (a : Γ(N, U))
    (s : Γ(E', U)) : valueAt c h (a • s) = δ.appLE U V h a • valueAt c h s :=
  (congrArg (E.presheaf.map (homOfLE h).op).hom (Hom.app_smul c a s)).trans
    (E.map_smul (homOfLE h) (δ.app U a) _)

/-- The values commute with restriction. -/
theorem valueAt_map {U U' : N.Opens} {V V' : Y.Opens} (h : V ≤ δ ⁻¹ᵁ U) (h' : V' ≤ δ ⁻¹ᵁ U')
    (hU : U' ≤ U) (hV : V' ≤ V) (s : Γ(E', U)) :
    valueAt c h' (E'.presheaf.map (homOfLE hU).op s) =
      E.presheaf.map (homOfLE hV).op (valueAt c h s) := by
  refine (congrArg (E.presheaf.map (homOfLE h').op).hom
    (ConcreteCategory.congr_hom (c.mapPresheaf.naturality (homOfLE hU).op) s)).trans ?_
  change (E.presheaf.map _ ≫ E.presheaf.map _) (c.app U s) =
    (E.presheaf.map _ ≫ E.presheaf.map _) (c.app U s)
  simp only [← Functor.map_comp]
  rfl

/-- A section is killed exactly when its values vanish. -/
theorem pushforward_map_app_eq_zero_iff (hδ : δ ≫ p = 𝟙 Y) (V : Y.Opens)
    (x : Γ(E', p ⁻¹ᵁ V)) :
    ((pushforward p).map c).app V x = 0 ↔ valueAt c (le_section_preimage hδ V) x = 0 := by
  have h : IsIso (E.presheaf.map (homOfLE (le_section_preimage hδ V)).op) := by
    rw [show homOfLE (le_section_preimage hδ V) =
      eqToHom (show V = δ ⁻¹ᵁ p ⁻¹ᵁ V by rw [← Scheme.Hom.comp_preimage, hδ]; rfl) from rfl]
    infer_instance
  exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
    (E.presheaf.map (homOfLE (le_section_preimage hδ V)).op)).1).symm

/-- **The generator of the functions vanishing on the section times a frame is a frame of the
sections killed by `c`.** -/
theorem exists_frame_sectionKernel (hδ : δ ≫ p = 𝟙 Y) {U : Y.Opens} (g : Γ(N, p ⁻¹ᵁ U))
    (hg : ∀ (V : Y.Opens) (hV : V ≤ U) (h₀ : V ≤ δ ⁻¹ᵁ p ⁻¹ᵁ V),
      Function.Injective (fun a => p.appLE V _ le_rfl a * N.presheaf.map
        (homOfLE (show p ⁻¹ᵁ V ≤ p ⁻¹ᵁ U from fun _ hx => hV hx)).op g) ∧
      ∀ x, δ.appLE _ V h₀ x = 0 ↔ ∃ a, p.appLE V _ le_rfl a * N.presheaf.map
        (homOfLE (show p ⁻¹ᵁ V ≤ p ⁻¹ᵁ U from fun _ hx => hV hx)).op g = x)
    {ι : Type*} [Fintype ι] {e : ι → Γ(E, U)} (he : IsFrame E e)
    {σ : ι → Γ(E', p ⁻¹ᵁ U)} (hσ : IsFrame E' σ)
    (hc : ∀ i, valueAt c (le_section_preimage hδ U) (σ i) = e i) :
    ∃ ε : ι → Γ(sectionKernel c p, U), IsFrame (sectionKernel c p) ε ∧
      ∀ i, ((kernel.ι ((pushforward p).map c)).app U (ε i) : Γ(E', p ⁻¹ᵁ U)) = g • σ i := by
  classical
  let S := ShortComplex.mk (kernel.ι ((pushforward p).map c)) ((pushforward p).map c)
    (kernel.condition _)
  have hS : S.Exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
  have : Mono S.f := inferInstanceAs (Mono (kernel.ι _))
  have hg0 : δ.appLE _ U (le_section_preimage hδ U) g = 0 :=
    ((hg U le_rfl _).2 g).2 ⟨1, by
      rw [map_one, one_mul]
      exact ConcreteCategory.congr_hom (N.presheaf.map_id _) g⟩
  choose ε hε using fun i => exists_app_eq_of_exact hS U (g • σ i : Γ(E', p ⁻¹ᵁ U))
    ((pushforward_map_app_eq_zero_iff c hδ U _).2
      (by rw [valueAt_smul, hg0, zero_smul]))
  refine ⟨ε, fun V hV => ?_, hε⟩
  have hpV : p ⁻¹ᵁ V ≤ p ⁻¹ᵁ U := fun _ hx => hV hx
  obtain ⟨hinj, hiff⟩ := hg V hV (le_section_preimage hδ V)
  have hframe : ∀ a : ι → Γ(Y, V),
      (kernel.ι ((pushforward p).map c)).app V (frameMap _ ε hV a) =
        frameMap E' σ hpV fun i =>
          p.appLE V _ le_rfl (a i) * N.presheaf.map (homOfLE hpV).op g := fun a => by
    refine (map_sum ((kernel.ι ((pushforward p).map c)).app V).hom _ _).trans
      (Finset.sum_congr rfl fun i _ => ?_)
    refine (Hom.app_smul _ (a i) _).trans ?_
    refine (congrArg (a i • ·) ((ConcreteCategory.congr_hom
      ((kernel.ι ((pushforward p).map c)).mapPresheaf.naturality (homOfLE hV).op) (ε i)).trans
        (congrArg (fun t => ((pushforward p).obj E').presheaf.map (homOfLE hV).op t)
          (hε i)))).trans ?_
    have h₁ : p.app V (a i) = p.appLE V _ le_rfl (a i) := by rw [Scheme.Hom.app_eq_appLE]
    exact (congrArg₂ (· • ·) h₁ (E'.map_smul (homOfLE hpV) g (σ i))).trans
      (mul_smul (p.appLE V _ le_rfl (a i)) (N.presheaf.map (homOfLE hpV).op g)
        (E'.presheaf.map (homOfLE hpV).op (σ i) : Γ(E', p ⁻¹ᵁ V))).symm
  refine ⟨fun a a' h => funext fun i => hinj ?_, fun y => ?_⟩
  · exact congrFun ((hσ _ hpV).1 (((hframe a).symm.trans (congrArg _ h)).trans (hframe a'))) i
  · obtain ⟨x, hx⟩ := (hσ _ hpV).2 ((kernel.ι ((pushforward p).map c)).app V y)
    have h0 : frameMap E e hV (fun i => δ.appLE _ V (le_section_preimage hδ V) (x i)) =
        frameMap E e hV fun _ => 0 := by
      refine Eq.trans ?_ (Eq.trans ((pushforward_map_app_eq_zero_iff c hδ V _).1
        (ConcreteCategory.congr_hom (congrArg (fun φ => Hom.app φ V)
          (kernel.condition ((pushforward p).map c))) y)) (by simp [frameMap]))
      refine Eq.trans ?_ (congrArg (valueAt c (le_section_preimage hδ V)) hx)
      refine ((map_sum (valueAt c (le_section_preimage hδ V)) _ _).trans
        (Finset.sum_congr rfl fun i _ => ?_)).symm
      refine (valueAt_smul c _ (x i) _).trans (congrArg (_ • ·) ?_)
      exact (valueAt_map c (le_section_preimage hδ U) _ hpV hV (σ i)).trans
        (congrArg _ (hc i))
    choose a ha using fun i => (hiff (x i)).1 (congrFun ((he V hV).1 h0) i)
    refine ⟨a, app_injective_of_mono _ V ((hframe a).trans ?_)⟩
    exact (congrArg (frameMap E' σ hpV) (funext ha)).trans hx

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.SchemeTorsor

open MonoidalCategory CartesianMonoidalCategory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y N : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) N}
  {p : N ⟶ Y} {δ : Y ⟶ N}

/-- The inverse image of a section of the bundle. -/
abbrev pullSection (m : MapOver p Q P) (W : FDComod.{u, u} k H) {U : Y.left.Opens}
    (s : Γ(P.associatedBundle W, U)) : Γ(Q.associatedBundle W, p.left ⁻¹ᵁ U) :=
  (bundleComparison m W).app U s

/-- **A spanning family times the generator is a frame of the sections of the associated bundle
that vanish on the section.** -/
theorem exists_frame_bundleKernel (m : MapOver p Q P) (md : MapOver δ P Q) (hδ : δ ≫ p = 𝟙 Y)
    (hm : md.hom ≫ m.hom = 𝟙 _) {U : Y.left.Opens} (g : Γ(N.left, p.left ⁻¹ᵁ U))
    (hg : ∀ (V : Y.left.Opens) (hV : V ≤ U) (h₀ : V ≤ δ.left ⁻¹ᵁ p.left ⁻¹ᵁ V),
      Function.Injective (fun a => p.left.appLE V _ le_rfl a * N.left.presheaf.map
        (homOfLE (show p.left ⁻¹ᵁ V ≤ p.left ⁻¹ᵁ U from fun _ hx => hV hx)).op g) ∧
      ∀ x, δ.left.appLE _ V h₀ x = 0 ↔ ∃ a, p.left.appLE V _ le_rfl a * N.left.presheaf.map
        (homOfLE (show p.left ⁻¹ᵁ V ≤ p.left ⁻¹ᵁ U from fun _ hx => hV hx)).op g = x)
    {W : FDComod.{u, u} k H} {e : Fin (Module.finrank k W) → Γ(P.associatedBundle W, U)}
    (he : P.IsSpanning W e) :
    ∃ ε, IsFrame (Scheme.Modules.sectionKernel (bundleComparison md W) p.left) ε ∧ ∀ i,
      ((kernel.ι ((Scheme.Modules.pushforward p.left).map (bundleComparison md W))).app U (ε i) :
        Γ(Q.associatedBundle W, p.left ⁻¹ᵁ U)) = g • pullSection m W (e i) := by
  have hδ' : δ.left ≫ p.left = 𝟙 Y.left := by
    rw [← Over.comp_left, hδ]
    rfl
  refine Scheme.Modules.exists_frame_sectionKernel (bundleComparison md W) hδ' g hg
    (isFrame_of_span P he) (isFrame_of_span Q (span_bundleComparison m he)) fun i => ?_
  have hle : δ.left ⁻¹ᵁ p.left ⁻¹ᵁ U ≤ U := by
    rw [← Scheme.Hom.comp_preimage, hδ']
    exact le_rfl
  refine (congrArg (fun t => (P.associatedBundle W).presheaf.map
    (homOfLE (Scheme.Modules.le_section_preimage hδ' U)).op t)
      (bundleComparison_section m md hm W U hle (e i))).trans ?_
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact ConcreteCategory.congr_hom ((P.associatedBundle W).presheaf.map_id _) (e i)

end AlgebraicGeometry.SchemeTorsor

end
