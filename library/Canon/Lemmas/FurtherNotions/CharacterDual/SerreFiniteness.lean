import Canon.Lemmas.FurtherNotions.CharacterDual.Concentrated
import Canon.Lemmas.FurtherNotions.CharacterDual.TorsionStems

/-!
# The positive stable stems are torsion groups

Serre's theorem, by the spectrum `K` with `[B, K] ≅ Hom (π_0 B, ℚ)` for every spectrum `B`, whose
homotopy group in degree `-k` consists of the homomorphisms from the stable stem `π_k` to `ℚ`. Let
`k > 0` be the least degree in which there is one that is not zero. The Eilenberg–MacLane spectrum
of `ℚ` maps to `K`, with an isomorphism on `π_0`, and the cofibre of this map has its first homotopy
group in degree `-k`. So it receives a map from the rational numbers in degree `-k` that is not
zero. But this map lifts to `K`, since there are no rational operations of degree `k + 1`, and the
maps to `K` from a spectrum without `π_0` are zero.

## Main results

* `FurtherNotions.CharacterDual.character_stem_eq_one`: the positive stable stems have no homomorphisms
  to the rational numbers.
* `FurtherNotions.CharacterDual.isMulTorsion_stem`: they are torsion groups.
-/

open CategoryTheory Limits SequentialSpectrum
open FoundationalLemmas.EilenbergMacLaneSpectrum

noncomputable section

namespace FurtherNotions.CharacterDual

variable {A : Type} [AddCommGroup A]

/-- The connective cover of a spectrum without homotopy in positive degrees has its homotopy in
degree zero. -/
theorem exists_isConcentrated_cover {Y : SequentialSpectrum.{0}}
    (hY : ∀ i > 0, Subsingleton (Y.homotopyGroup i)) (e : Y.homotopyGroup 0 ≃* Multiplicative A) :
    ∃ (T : SequentialSpectrum.{0}) (ε : HomotopyClasses T Y), IsConcentrated A 0 T ∧
      ∀ c : HomotopyClasses sphereSpectrum T, c ≫ ε = 0 → c = 0 := by
  obtain ⟨Z, ε, hZ, hε⟩ := exists_connectiveCover (toHomotopyCategory.obj Y)
  have hsub (i : ℕ ⊕ ℕ) (h : ∀ f : spheres i ⟶ Z, f = 0) :
      Subsingleton ((ofHo Z).homotopyGroup (sphereDim i)) := by
    obtain ⟨c⟩ := nonempty_equiv_spheres i (ofHo Z)
    exact ⟨fun a b => c.symm.injective ((h _).trans (h _).symm)⟩
  refine ⟨ofHo Z, ε, ⟨?_, fun k hk => ?_⟩, fun c hc => (hε 0).1 (hc.trans zero_comp.symm)⟩
  · have h : Function.Bijective ((hoHomotopyGroupCommGrp 0).map ε).hom :=
      (Function.Bijective.of_comp_iff _ (sphereHomotopyClassesEquiv (ofHo Z)).bijective).1
        ((congrArg Function.Bijective
          (funext fun c => sphereHomotopyClassesEquiv_comp_hom c ε)).mp
            ((sphereHomotopyClassesEquiv Y).bijective.comp (hε 0)))
    exact ⟨(MulEquiv.ofBijective _ h).trans e⟩
  · obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact hsub (.inl n) fun f => (hε n).1 ((eq_zero_of_subsingleton
        (hY n (by omega)) _).trans zero_comp.symm)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact hsub (.inr (m + 1)) fun f => eq_zero_of_isCell hZ m f

/-- The case of degree zero of `exists_ne_zero`. -/
theorem exists_ne_zero_zero (hA : Module.Baer ℤ A) {φ : ℚ →+ A} (hφ : φ ≠ 0)
    {Y : SequentialSpectrum.{0}} (hY : ∀ i > 0, Subsingleton (Y.homotopyGroup i))
    (e : Y.homotopyGroup 0 ≃* Multiplicative A) :
    ∃ X, IsConcentrated ℚ 0 X ∧ ∃ f : HomotopyClasses X Y, f ≠ 0 := by
  obtain ⟨T, ε, hT, hε⟩ := exists_isConcentrated_cover hY e
  obtain ⟨τ, hτ⟩ := hT.exists_isEilenbergMacLane
  obtain ⟨H, I, θ, ι, f, hH, hI, hf⟩ := exists_map_isEilenbergMacLane φ
  obtain ⟨a, ha, -⟩ := exists_isIso_of_isEilenbergMacLane hA hI hτ
  refine ⟨H, ⟨⟨MulEquiv.ofBijective θ hH.1⟩, hH.2⟩, (toHomotopyCategory.map f ≫ a) ≫ ε,
    fun h => hφ (AddMonoidHom.ext fun q => ?_)⟩
  obtain ⟨x, hx⟩ := hH.1.2 (Multiplicative.ofAdd q)
  let c : HomotopyClasses sphereSpectrum H := (sphereHomotopyClassesEquiv H).symm x
  have hc : c ≫ toHomotopyCategory.map f = 0 := by
    rw [← cancel_mono a, Category.assoc, zero_comp]
    exact hε _ ((Category.assoc _ _ _).trans ((congrArg (c ≫ ·) h).trans comp_zero))
  have hx' : f.homotopyGroupMap 0 x = 1 := by
    rw [← (sphereHomotopyClassesEquiv H).apply_symm_apply x, ← sphereHomotopyClassesEquiv_comp]
    exact (congrArg _ hc).trans (mul_eq_left.1 ((sphereHomotopyClassesEquiv_add 0 0).symm.trans
      (congrArg _ (add_zero _))))
  have h' := hf x
  rw [hx', map_one, hx] at h'
  exact congrArg Multiplicative.toAdd h'.symm

/-- A spectrum without homotopy in the degrees above `-k` whose homotopy group in that degree is
divisible and receives a homomorphism from the rational numbers receives a map from the rational
numbers in the degree `-k`. -/
theorem exists_ne_zero (hA : Module.Baer ℤ A) {φ : ℚ →+ A} (hφ : φ ≠ 0) (k : ℕ)
    {Y : SequentialSpectrum.{0}} (hY : ∀ i > -(k : ℤ), Subsingleton (Y.homotopyGroup i))
    (e : Y.homotopyGroup (-(k : ℤ)) ≃* Multiplicative A) :
    ∃ X, IsConcentrated ℚ (-(k : ℤ)) X ∧ ∃ f : HomotopyClasses X Y, f ≠ 0 := by
  induction k generalizing Y with
  | zero => exact exists_ne_zero_zero hA hφ hY e
  | succ k ih =>
    have hk : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
    obtain ⟨c⟩ := nonempty_mulEquiv_homotopyGroup_of_eq Y.suspension hk.symm
    obtain ⟨X, hX, f, hf⟩ := ih (Y := Y.suspension) (fun i hi => by
      obtain ⟨l, rfl⟩ : ∃ l : ℤ, i = l + 1 := ⟨i - 1, by omega⟩
      have := hY l (by omega)
      exact (Y.suspensionHomotopyGroupEquiv l).symm.toEquiv.subsingleton)
      (c.trans ((Y.suspensionHomotopyGroupEquiv _).symm.trans e))
    let s : hoSuspension.obj (toHomotopyCategory.obj X.loop) ≅ toHomotopyCategory.obj X :=
      hoSuspensionLoopEquivalence.counitIso.app (toHomotopyCategory.obj X)
    obtain ⟨g, hg⟩ := hoSuspension.map_surjective (Y := toHomotopyCategory.obj Y) (s.hom ≫ f)
    refine ⟨X.loop, (hk.symm ▸ hX).loop, g, fun h => hf ?_⟩
    exact (cancel_epi s.hom).1 (hg.symm.trans
      ((congrArg hoSuspension.map h).trans ((hoSuspension.map_zero _ _).trans comp_zero.symm)))

/-- The homomorphisms of a group to the rational numbers form a divisible group. -/
theorem baer_addMonoidHom (G : Type) [AddCommGroup G] : Module.Baer ℤ (G →+ ℚ) := by
  let _ : DivisibleBy (G →+ ℚ) ℤ := divisibleByOfSMulRightSurj _ _ fun {n} hn χ =>
    ⟨(n : ℚ)⁻¹ • χ, AddMonoidHom.ext fun x => by
      simp [hn]⟩
  exact .of_divisible _

/-- A positive stable stem has no homomorphisms to the rational numbers. -/
theorem character_stem_eq_one {k : ℕ} (hk : 0 < k)
    (χ : sphereSpectrum.{0}.homotopyGroup k →* Multiplicative ℚ) : χ = 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  by_contra hχ
  obtain ⟨K, κ, hK⟩ := exists_representsCharacters (Multiplicative ℚ) (.of_divisible ℚ)
  obtain ⟨H, θ, hH⟩ := exists_isEilenbergMacLane ℚ
  obtain ⟨e, he⟩ := (hK H).2 θ
  replace he : ∀ x : H.homotopyGroup 0, κ (((hoHomotopyGroupCommGrp 0).map e).hom x) = θ x :=
    DFunLike.congr_fun he
  have hκ : Function.Injective κ := injective_character_of_sphereUnit K κ (hK _).1
  obtain ⟨Z, p, δ, hZ⟩ := exists_isExact e
  have hlift {i : ℕ ⊕ ℕ} (v : spheres i ⟶ Z) : ∃ v', v' ≫ p = v :=
    exists_comp_eq_of_injective hZ (eq_zero_of_comp_eq_zero hH he) v
  have hzero (v : HomotopyClasses sphereSpectrum K) : v ≫ p = 0 := by
    obtain ⟨y, hy⟩ := hH.1.2 (κ (sphereHomotopyClassesEquiv K v))
    have hw : (sphereHomotopyClassesEquiv H).symm y ≫ e = v :=
      (sphereHomotopyClassesEquiv K).injective (hκ
        ((congrArg κ (sphereHomotopyClassesEquiv_comp_hom _ e)).trans ((he _).trans
          ((congrArg θ (Equiv.apply_symm_apply _ y)).trans hy))))
    rw [← hw, Category.assoc, hZ.comp₁, comp_zero]
  have hsub (i : ℕ ⊕ ℕ) (h : Subsingleton (K.homotopyGroup (sphereDim i))) :
      Subsingleton ((ofHo Z).homotopyGroup (sphereDim i)) := by
    obtain ⟨c⟩ := nonempty_equiv_spheres i (ofHo Z)
    have h0 (v : spheres i ⟶ Z) : v = 0 := by
      obtain ⟨v', rfl⟩ := hlift v
      rw [eq_zero_of_subsingleton h v', zero_comp]
    exact ⟨fun a b => c.symm.injective ((h0 _).trans (h0 _).symm)⟩
  have hsub0 : Subsingleton ((ofHo Z).homotopyGroup 0) := by
    have h0 (v : HomotopyClasses sphereSpectrum (ofHo Z)) : v = 0 := by
      obtain ⟨v', rfl⟩ := hlift (i := .inl 0) v
      exact hzero v'
    exact ⟨fun a b => (sphereHomotopyClassesEquiv (ofHo Z)).symm.injective
      ((h0 _).trans (h0 _).symm)⟩
  have hZ0 : ∀ i > -(k : ℤ), Subsingleton ((ofHo Z).homotopyGroup i) := fun i hi => by
    obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
    · cases n with
      | zero => exact hsub0
      | succ n =>
        exact hsub (.inl (n + 1)) (subsingleton_homotopyGroup_of_pos_of_character K κ
          (fun B => (hK B).1) ((n + 1 : ℕ) : ℤ) (by omega))
    · cases n with
      | zero => exact hsub0
      | succ n =>
        obtain ⟨c⟩ := nonempty_mulEquiv_homotopyGroup_neg_character K κ hK (n + 1)
        refine hsub (.inr (n + 1)) (c.toEquiv.subsingleton_congr.2 ⟨fun a b => ?_⟩)
        exact (ih (n + 1) (by omega) n.succ_pos a).trans (ih (n + 1) (by omega) n.succ_pos b).symm
  -- the homotopy group of the cofibre in the degree `-k`
  obtain ⟨cK, hcK⟩ := exists_equiv_homotopyClasses_iterate_loop_sphereSpectrum k K
  obtain ⟨cZ, hcZ⟩ := exists_equiv_homotopyClasses_iterate_loop_sphereSpectrum k (ofHo Z)
  let b : (spheres (.inr k) ⟶ toHomotopyCategory.obj K) ≃ (spheres (.inr k) ⟶ Z) :=
    Equiv.ofBijective (· ≫ p) ⟨fun g g' h => sub_eq_zero.1 (by
      obtain ⟨w, hw⟩ := hZ.in₁ (g - g') (by rw [Preadditive.sub_comp, sub_eq_zero]; exact h)
      rw [← hw, eq_zero_of_subsingleton (hH.2 _ (by simp [sphereDim]; omega)) w, zero_comp]),
      fun v => hlift v⟩
  let c : K.homotopyGroup (-(k : ℤ)) ≃* (ofHo Z).homotopyGroup (-(k : ℤ)) :=
    MulEquiv.mk' (cK.symm.trans (b.trans cZ)) fun x y => by
      have h : cK.symm (x * y) = hoAdd K (cK.symm x) (cK.symm y) :=
        cK.injective (by rw [hcK, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply])
      exact (congrArg (fun g => cZ (g ≫ p)) h).trans
        ((congrArg cZ (hoAdd_comp p _ _)).trans (hcZ _ _))
  obtain ⟨d⟩ := nonempty_mulEquiv_homotopyGroup_neg_character K κ hK k
  let φ : ℚ →+ Additive (sphereSpectrum.{0}.homotopyGroup k) →+ ℚ :=
    (LinearMap.toSpanSingleton ℚ _ χ.toAdditiveLeft).toAddMonoidHom
  have hφ : φ ≠ 0 := fun h => hχ (MonoidHom.toAdditiveLeft.injective
    ((one_smul ℚ χ.toAdditiveLeft).symm.trans (DFunLike.congr_fun h 1)))
  obtain ⟨X, hX, f, hf⟩ := exists_ne_zero (baer_addMonoidHom _) hφ k hZ0
    (c.symm.trans (d.trans MonoidHom.toAdditiveLeftMulEquiv))
  refine hf ?_
  have hH' : IsConcentrated ℚ 0 H := ⟨⟨MulEquiv.ofBijective θ hH.1⟩, hH.2⟩
  obtain ⟨g, rfl⟩ := hZ.in₂ f (hX.eq_zero (j := k + 1) (by omega)
    ((by push_cast; ring : (0 : ℤ) + 1 = -(k : ℤ) + (k + 1 : ℕ)) ▸ hH'.suspension) (f ≫ δ))
  have : Subsingleton ((hoHomotopyGroupCommGrp 0).obj (toHomotopyCategory.obj X)) :=
    hX.subsingleton 0 (by omega)
  have hg : g = 0 := (hK X).1 (MonoidHom.ext fun x => by
    rw [Subsingleton.elim x 1, map_one, map_one])
  exact (congrArg (· ≫ p) hg).trans zero_comp

/-- **Serre's theorem**: the stable stems in positive degrees are torsion groups. -/
theorem isMulTorsion_stem {j : ℕ} (hj : 0 < j) :
    IsMulTorsion (sphereSpectrum.{0}.homotopyGroup j) :=
  isMulTorsion_of_subsingleton (F := ℚ) ⟨fun χ χ' =>
    (character_stem_eq_one hj χ).trans (character_stem_eq_one hj χ').symm⟩

end FurtherNotions.CharacterDual
