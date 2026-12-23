import Canon.Lemmas.FurtherNotions.CharacterDual.Existence
import Canon.Lemmas.StableHomotopy.PositiveStemCharacter

/-!
# Eilenberg–MacLane spectra are unique

A spectrum without homotopy in negative degrees is built from spheres of dimension at least `0`,
so its maps to a spectrum with homotopy in negative degrees only vanish. It follows that two
Eilenberg–MacLane spectra of a divisible group are isomorphic.

## Main results

* `FurtherNotions.CharacterDual.eq_zero_of_connective`
* `FurtherNotions.CharacterDual.exists_isIso_of_isEilenbergMacLane`
-/

open CategoryTheory Limits Opposite Triangulated.CompactThick SequentialSpectrum

noncomputable section

namespace FurtherNotions.CharacterDual

/-- The dimension of a sphere. -/
def sphereDim : ℕ ⊕ ℕ → ℤ := Sum.elim (fun k => k) fun k => -k

/-- The maps out of a sphere are the elements of a homotopy group. -/
theorem nonempty_equiv_spheres (i : ℕ ⊕ ℕ) (X : SequentialSpectrum.{0}) :
    Nonempty ((spheres i ⟶ toHomotopyCategory.obj X) ≃ X.homotopyGroup (sphereDim i)) := by
  match i with
  | .inl k =>
    obtain ⟨e, -⟩ := exists_equiv_homotopyClasses_iterate_suspension_sphereSpectrum k X
    exact ⟨e⟩
  | .inr k =>
    obtain ⟨e, -⟩ := exists_equiv_homotopyClasses_iterate_loop_sphereSpectrum k X
    exact ⟨e⟩

/-- A map out of a sphere is zero when the homotopy group is trivial. -/
theorem eq_zero_of_subsingleton {i : ℕ ⊕ ℕ} {X : SequentialSpectrum.{0}}
    (h : Subsingleton (X.homotopyGroup (sphereDim i))) (f : spheres i ⟶ toHomotopyCategory.obj X) :
    f = 0 := by
  obtain ⟨e⟩ := nonempty_equiv_spheres i X
  exact e.injective (Subsingleton.elim _ _)

/-- The objects built from the spheres of dimension at least `0` have no homotopy in negative
degrees. -/
theorem eq_zero_of_isCell {X : HomotopyCategory.{0}}
    (hX : IsCell.{0} hoSuspension (fun k : ℕ => spheres (.inl k)) X) (k : ℕ)
    (f : spheres (.inr (k + 1)) ⟶ X) : f = 0 := by
  induction hX generalizing k with
  | gen i =>
    refine eq_zero_of_subsingleton ?_ f
    obtain ⟨e⟩ := nonempty_mulEquiv_homotopyGroup_iterate_suspension sphereSpectrum i
      (-((k + 1 : ℕ) : ℤ) - i)
    obtain ⟨c⟩ := nonempty_mulEquiv_homotopyGroup_of_eq (suspension^[i] sphereSpectrum)
      (show -((k + 1 : ℕ) : ℤ) = -((k + 1 : ℕ) : ℤ) - i + i by ring)
    have := subsingleton_homotopyGroup_sphereSpectrum_of_neg (-((k + 1 : ℕ) : ℤ) - i) (by omega)
    exact (c.trans e).toEquiv.subsingleton
  | @sum J X _ ih =>
    obtain ⟨a, ha⟩ := factorsFiniteSums_spheres _ X f
    rw [← ha, sigmaRestrict, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [← Category.assoc, ih j k (f ≫ sigmaProj X j), zero_comp]
  | @cone X Y Z a b δ h _ _ ihX ihY =>
    obtain ⟨g, hg⟩ : ∃ g : spheres (.inr (k + 1)) ⟶ Y, g ≫ b = f := h.in₂ f (by
      let e : hoSuspension.obj (spheres (.inr (k + 2))) ≅ spheres (.inr (k + 1)) :=
        hoSuspension.mapIso (eqToIso (congrArg toHomotopyCategory.obj
          (Function.iterate_succ_apply' loop (k + 1) sphereSpectrum))) ≪≫
            hoSuspensionLoopEquivalence.counitIso.app (spheres (.inr (k + 1)))
      obtain ⟨c, hc⟩ := hoSuspension.map_surjective (e.hom ≫ f ≫ δ)
      rw [← cancel_epi e.hom, ← hc, ihX (k + 1) c, Functor.map_zero, comp_zero])
    rw [← hg, ihY k g, zero_comp]

/-- **Connective covers.** Every spectrum receives a map from one that is built from the spheres of
dimension at least `0`, bijective on the maps out of these spheres. -/
theorem exists_connectiveCover (X : HomotopyCategory.{0}) :
    ∃ (Z : HomotopyCategory.{0}) (ε : Z ⟶ X),
      IsCell.{0} hoSuspension (fun k : ℕ => spheres (.inl k)) Z ∧
        ∀ k : ℕ, Function.Bijective fun f : spheres (.inl k) ⟶ Z => f ≫ ε := by
  let G : ℕ → HomotopyCategory.{0} := fun k => spheres (.inl k)
  have hdown {k : ℕ} {X : HomotopyCategory.{0}} (hX : IsCell.{0} hoSuspension G X)
      (f : G k ⟶ hoSuspension.obj X) (hf : f ≠ 0) :
      ∃ j, Nonempty (hoSuspension.obj (G j) ≅ G k) := by
    cases k with
    | zero =>
      refine absurd ?_ hf
      let e : hoSuspension.obj (spheres (.inr 1)) ≅ spheres (.inl 0) :=
        hoSuspensionLoopEquivalence.counitIso.app (spheres (.inl 0))
      obtain ⟨c, hc⟩ := hoSuspension.map_surjective (e.hom ≫ f)
      rw [← cancel_epi e.hom, ← hc, eq_zero_of_isCell hX 0 c, Functor.map_zero, comp_zero]
    | succ k => exact ⟨k, ⟨eqToIso (congrArg toHomotopyCategory.obj
        (Function.iterate_succ_apply' suspension k sphereSpectrum).symm)⟩⟩
  have (k : ℕ) : Small.{0} ((preadditiveYoneda.obj X).obj (op (G k))) :=
    inferInstanceAs (Small.{0} (G k ⟶ X))
  exact exists_cell (G := G) exists_isExact (fun k => factorsFiniteSums_spheres _)
    (fun hX f hf => hdown hX f hf) (isCohomological_yoneda.{0} (S := hoSuspension) X)

/-- **Connective spectra have no maps to coconnective ones.** A map from a spectrum without
homotopy in negative degrees to a spectrum with homotopy in negative degrees only is zero. -/
theorem eq_zero_of_connective {H F : SequentialSpectrum.{0}}
    (hH : ∀ k < 0, Subsingleton (H.homotopyGroup k))
    (hF : ∀ k ≥ 0, Subsingleton (F.homotopyGroup k)) (u : HomotopyClasses H F) : u = 0 := by
  let G : ℕ → HomotopyCategory.{0} := fun k => spheres (.inl k)
  have hup (k : ℕ) : ∃ j, Nonempty (hoSuspension.obj (G k) ≅ G j) :=
    ⟨k + 1, ⟨eqToIso (congrArg toHomotopyCategory.obj
      (Function.iterate_succ_apply' suspension k sphereSpectrum).symm)⟩⟩
  let X : HomotopyCategory.{0} := toHomotopyCategory.obj H
  obtain ⟨Z, ε, hZ, hε⟩ := exists_connectiveCover X
  have hiso := isIso_of_bijective exists_isExact exists_spheres_iso isZero_of_spheres ε
  have : IsIso ε := hiso fun i => by
    match i with
    | .inl k => exact hε k
    | .inr 0 => exact hε 0
    | .inr (k + 1) =>
      have h0 := eq_zero_of_isCell hZ k
      have h1 (f : spheres (.inr (k + 1)) ⟶ X) : f = 0 :=
        eq_zero_of_subsingleton (hH _ (by simp [sphereDim]; omega)) f
      exact ⟨fun f g _ => (h0 f).trans (h0 g).symm, fun f => ⟨0, zero_comp.trans (h1 f).symm⟩⟩
  -- maps to `F` are compared with maps to the point
  let P : HomotopyCategory.{0} := toHomotopyCategory.obj point
  have hP : IsZero P := pointIsTerminalHo.isZero
  let r : (preadditiveYoneda.obj P).obj (op (toHomotopyCategory.obj F)) :=
    (0 : toHomotopyCategory.obj F ⟶ P)
  have hr := (bijective_pull_of_isCell (G := G) hup (isCohomological_yoneda.{0} P) (r := r)
    (fun k => ⟨fun f g _ => (eq_zero_of_subsingleton (hF _ (by simp [sphereDim])) f).trans
      (eq_zero_of_subsingleton (hF _ (by simp [sphereDim])) g).symm,
        fun f => ⟨0, hP.eq_of_tgt _ _⟩⟩)
    hZ).1
  rw [← cancel_epi ε, comp_zero]
  exact hr (hP.eq_of_tgt _ _)

/-- When a map is injective on the maps out of spheres, the maps from a sphere to its cofibre come
from its target. -/
theorem exists_comp_eq_of_injective {X Y Z : HomotopyCategory.{0}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {δ : Z ⟶ hoSuspension.obj X} (h : IsExact hoSuspension f g δ)
    (hf : ∀ i (c : spheres i ⟶ X), c ≫ f = 0 → c = 0) {i : ℕ ⊕ ℕ} (v : spheres i ⟶ Z) :
    ∃ v', v' ≫ g = v := by
  refine h.in₂ v ?_
  obtain ⟨j, ⟨e⟩⟩ := exists_spheres_iso i
  obtain ⟨c, hc⟩ := hoSuspension.map_surjective (e.hom ≫ v ≫ δ)
  have hc0 : c = 0 := hf j c (hoSuspension.map_injective (by
    rw [Functor.map_comp, hc, Category.assoc, Category.assoc, h.comp₃, comp_zero, comp_zero,
      Functor.map_zero]))
  rw [← cancel_epi e.hom, ← hc, hc0, Functor.map_zero, comp_zero]

/-- A map from an Eilenberg–MacLane spectrum that a homomorphism from `π_0` of the target turns into
the identification of its homotopy is injective on the maps out of spheres. -/
theorem eq_zero_of_comp_eq_zero {A : Type} [AddCommGroup A] {H K : SequentialSpectrum.{0}}
    {θ : H.homotopyGroup 0 →* Multiplicative A} (hH : H.IsEilenbergMacLane θ)
    {κ : K.homotopyGroup 0 →* Multiplicative A} {g : HomotopyClasses H K}
    (hg : ∀ x : H.homotopyGroup 0, κ (((hoHomotopyGroupCommGrp 0).map g).hom x) = θ x) (i : ℕ ⊕ ℕ)
    (c : spheres i ⟶ toHomotopyCategory.obj H) (hc : c ≫ g = 0) : c = 0 := by
  by_cases hi : sphereDim i = 0
  · have key (c : HomotopyClasses sphereSpectrum H) (hc : c ≫ g = 0) : c = 0 := by
      refine (sphereHomotopyClassesEquiv H).injective (hH.1.1 ?_)
      have h0 : (0 : HomotopyClasses sphereSpectrum H) ≫ g = 0 := zero_comp
      rw [← hg, ← hg, ← sphereHomotopyClassesEquiv_comp_hom,
        ← sphereHomotopyClassesEquiv_comp_hom, hc, h0]
    match i with
    | .inl 0 => exact key c hc
    | .inr 0 => exact key c hc
    | .inl (k + 1) => simp [sphereDim] at hi; omega
    | .inr (k + 1) => simp [sphereDim] at hi; omega
  · exact eq_zero_of_subsingleton (hH.2 _ hi) c

/-- **Eilenberg–MacLane spectra of a divisible group are unique.** -/
theorem exists_isIso_of_isEilenbergMacLane {A : Type} [AddCommGroup A] (hA : Module.Baer ℤ A)
    {H H' : SequentialSpectrum.{0}} {θ : H.homotopyGroup 0 →* Multiplicative A}
    {θ' : H'.homotopyGroup 0 →* Multiplicative A} (h : H.IsEilenbergMacLane θ)
    (h' : H'.IsEilenbergMacLane θ') :
    ∃ a : HomotopyClasses H H', IsIso a ∧
      ∀ x, θ' (((hoHomotopyGroupCommGrp 0).map a).hom x) = θ x := by
  obtain ⟨K, κ, hK⟩ := exists_representsCharacters (Multiplicative A) hA
  obtain ⟨g, hg⟩ := (hK H).2 θ
  obtain ⟨g', hg'⟩ := (hK H').2 θ'
  have hκ : Function.Injective κ := injective_character_of_sphereUnit K κ (hK _).1
  have hval (x : H'.homotopyGroup 0) : κ (((hoHomotopyGroupCommGrp 0).map g').hom x) = θ' x :=
    DFunLike.congr_fun hg' x
  obtain ⟨Z, p, δ, hZ⟩ := exists_isExact g'
  have hZ0 : ∀ k ≥ 0, Subsingleton ((ofHo Z).homotopyGroup k) := by
    intro k hk
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    obtain ⟨e⟩ := nonempty_equiv_spheres (.inl k) (ofHo Z)
    have hv (v : spheres (.inl k) ⟶ Z) : v = 0 := by
      obtain ⟨v', rfl⟩ := exists_comp_eq_of_injective hZ (eq_zero_of_comp_eq_zero h' hval) v
      cases k with
      | zero =>
        obtain ⟨y, hy⟩ := h'.1.2 (κ (sphereHomotopyClassesEquiv K v'))
        let w : spheres (.inl 0) ⟶ toHomotopyCategory.obj H' :=
          (sphereHomotopyClassesEquiv H').symm y
        have hw : w ≫ g' = v' := (sphereHomotopyClassesEquiv K).injective (hκ
          ((congrArg κ (sphereHomotopyClassesEquiv_comp_hom _ g')).trans ((hval _).trans
            ((congrArg θ' (Equiv.apply_symm_apply _ y)).trans hy))))
        rw [← hw, Category.assoc, hZ.comp₁, comp_zero]
      | succ k =>
        rw [eq_zero_of_subsingleton (subsingleton_homotopyGroup_of_pos_of_character K κ
          (fun B => (hK B).1) _ (by simp [sphereDim])) v', zero_comp]
    exact ⟨fun a b => e.symm.injective ((hv _).trans (hv _).symm)⟩
  obtain ⟨a, ha⟩ := hZ.in₁ g (eq_zero_of_connective (fun k hk => h.2 k hk.ne) hZ0 (g ≫ p))
  have hθ (x : H.homotopyGroup 0) : θ' (((hoHomotopyGroupCommGrp 0).map a).hom x) = θ x := by
    refine (hval _).symm.trans (Eq.trans (congrArg κ ?_) (DFunLike.congr_fun hg x))
    rw [← ha, Functor.map_comp]
    rfl
  have hbij : Function.Bijective fun c : HomotopyClasses sphereSpectrum H => c ≫ a := by
    have h1 : Function.Bijective ((hoHomotopyGroupCommGrp 0).map a).hom :=
      (Function.Bijective.of_comp_iff' h'.1 _).1 ((congrArg Function.Bijective
        (show θ' ∘ ((hoHomotopyGroupCommGrp 0).map a).hom = θ from funext hθ)).mpr h.1)
    refine (Function.Bijective.of_comp_iff' (sphereHomotopyClassesEquiv H').bijective _).1 ?_
    exact (congrArg Function.Bijective
      (funext fun c => sphereHomotopyClassesEquiv_comp_hom c a)).mpr
        (h1.comp (sphereHomotopyClassesEquiv H).bijective)
  have hiso := isIso_of_bijective exists_isExact exists_spheres_iso isZero_of_spheres a
  refine ⟨a, hiso fun i => ?_, hθ⟩
  by_cases hi : sphereDim i = 0
  · match i with
    | .inl 0 => exact hbij
    | .inr 0 => exact hbij
    | .inl (k + 1) => simp [sphereDim] at hi; omega
    | .inr (k + 1) => simp [sphereDim] at hi; omega
  · have h0 (f : spheres i ⟶ toHomotopyCategory.obj H) := eq_zero_of_subsingleton (h.2 _ hi) f
    have h1 (f : spheres i ⟶ toHomotopyCategory.obj H') := eq_zero_of_subsingleton (h'.2 _ hi) f
    exact ⟨fun f g _ => (h0 f).trans (h0 g).symm, fun f => ⟨0, zero_comp.trans (h1 f).symm⟩⟩

end FurtherNotions.CharacterDual
