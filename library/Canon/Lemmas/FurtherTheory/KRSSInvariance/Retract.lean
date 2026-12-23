import Canon.Lemmas.FoamCategories.KRSS.BlockTransport
import Canon.Lemmas.FoamCategories.KRSS.BlockVanishing
import Canon.Lemmas.Soergel.KoszulGrading
import Canon.Lemmas.Soergel.Minimal

/-!
# Retractions in reduced block homology

The reduced homology at a block is a functor of the module of Hochschild classes with its
differential and the operators of the variables of the block. So a retraction of these modules
that is compatible with the operators identifies the reduced block homologies, and a twisted
direct sum whose twisting map is split injective on classes has the reduced block homology of
the complement.

## Main results

* `FurtherTheory.BlockCompatible`: maps that respect invariants and multiples of the first
  variable.
* `FurtherTheory.nonempty_reducedBlockHomology_equiv_of_retract`.
* `FurtherTheory.nonempty_reducedBlockHomology_twist_equiv`.
-/

noncomputable section

namespace FurtherTheory

open Soergel Soergel.BimoduleComplex Soergel.TwistedAction KnotsQuivers FoamCat

variable {k : Type} [CommRing k]

section Graded

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {κ κ' : Type*} [DecidableEq κ] [DecidableEq κ']
  {P : κ → Submodule k V} (hP : DirectSum.IsInternal P)
  {Q : κ' → Submodule k W} (hQ : DirectSum.IsInternal Q)

include hP hQ in
/-- A homogeneous map commutes with the projections onto the pieces. -/
theorem proj_apply_homogeneous {f : V →ₗ[k] W} (e : κ ≃ κ')
    (hf : ∀ i, ∀ v ∈ P i, f v ∈ Q (e i)) (i : κ) (v : V) :
    Internal.proj Q hQ (e i) (f v) = f (Internal.proj P hP i v) := by
  refine LinearMap.congr_fun (f := Internal.proj Q hQ (e i) ∘ₗ f)
    (g := f ∘ₗ Internal.proj P hP i) (Internal.ext_of_isInternal P hP fun j w hw => ?_) v
  simp only [LinearMap.comp_apply]
  rcases eq_or_ne i j with rfl | hij
  · rw [Internal.proj_of_mem P hP hw, Internal.proj_of_mem Q hQ (hf i w hw)]
  · rw [Internal.proj_of_mem_ne P hP hij hw, map_zero,
      Internal.proj_of_mem_ne Q hQ (e.injective.ne hij) (hf j w hw)]

end Graded

/-- The classes are the direct sum of the classes of the three degrees. -/
theorem isInternal_hochschildPiece {n : ℕ} (M : BimoduleComplex k n) (S : Finset (Fin n)) :
    DirectSum.IsInternal fun d : ℤ × ℤ × ℤ => M.hochschildPiece S d.1 d.2.1 d.2.2 :=
  (M.HochschildTotal S).isInternal

section Compatible

variable {n m p : ℕ} {M : BimoduleComplex k n} {N : BimoduleComplex k m}
  {P : BimoduleComplex k p} {r : ℕ}

/-- A map of Hochschild classes that carries the invariants of the block to invariants and the
multiples of the first variable to multiples. -/
def BlockCompatible (M : BimoduleComplex k n) (N : BimoduleComplex k m) (r : ℕ)
    (Φ : M.HochschildTotal (outsideBlock n r) →ₗ[k] N.HochschildTotal (outsideBlock m r)) :
    Prop :=
  (blockInvariants M r).map Φ ≤ blockInvariants N r ∧
    (blockMultiples M r).map Φ ≤ blockMultiples N r

namespace BlockCompatible

/-- Compatible maps compose. -/
theorem comp {Φ : M.HochschildTotal (outsideBlock n r) →ₗ[k] N.HochschildTotal (outsideBlock m r)}
    {Ψ : N.HochschildTotal (outsideBlock m r) →ₗ[k] P.HochschildTotal (outsideBlock p r)}
    (hΨ : BlockCompatible N P r Ψ) (hΦ : BlockCompatible M N r Φ) :
    BlockCompatible M P r (Ψ ∘ₗ Φ) := by
  constructor
  · rw [Submodule.map_comp]
    exact (Submodule.map_mono hΦ.1).trans hΨ.1
  · rw [Submodule.map_comp]
    exact (Submodule.map_mono hΦ.2).trans hΨ.2

/-- The negative of a compatible map is compatible. -/
theorem neg {Φ : M.HochschildTotal (outsideBlock n r) →ₗ[k] N.HochschildTotal (outsideBlock m r)}
    (hΦ : BlockCompatible M N r Φ) : BlockCompatible M N r (-Φ) :=
  ⟨fun _ ⟨z, hz, h⟩ => h ▸ neg_mem (hΦ.1 ⟨z, hz, rfl⟩),
    fun _ ⟨z, hz, h⟩ => h ▸ neg_mem (hΦ.2 ⟨z, hz, rfl⟩)⟩

/-- A map of bimodules gives a compatible map of classes. -/
theorem hochschildHom {N : BimoduleComplex k n} (f : biHom M N) :
    BlockCompatible M N r (hochschildHom (outsideBlock n r) M N f) :=
  ⟨blockInvariants_map_le r f.2, blockMultiples_map_le r f.2⟩

/-- A map that intertwines the operators of the variables of the block is compatible. -/
theorem of_comm (hn : r ≤ n) (hr : 1 ≤ r)
    {Φ : M.HochschildTotal (outsideBlock n r) →ₗ[k] N.HochschildTotal (outsideBlock m r)}
    (hθ : ∀ (i : Fin n) (i' : Fin m), i.val = i'.val → i.val < r → ∀ z,
      Φ (M.hochschildEnd _ ⟨M.theta i, M.theta_mem_biCentralizer i⟩ z) =
        N.hochschildEnd _ ⟨N.theta i', N.theta_mem_biCentralizer i'⟩ (Φ z))
    (hX : ∀ (i : Fin n) (i' : Fin m), i.val = 0 → i'.val = 0 → ∀ z,
      Φ (hochschildX M _ i z) = hochschildX N _ i' (Φ z))
    (hm : r ≤ m) : BlockCompatible M N r Φ := by
  have hinv : (blockInvariants M r).map Φ ≤ blockInvariants N r := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [SetLike.mem_coe, blockInvariants, Submodule.mem_iInf, LinearMap.mem_ker] at hz ⊢
    intro i' hi'
    rw [← hθ ⟨i'.val, by omega⟩ i' rfl hi', hz ⟨i'.val, by omega⟩ hi', map_zero]
  refine ⟨hinv, ?_⟩
  simp only [blockMultiples, Submodule.map_iSup]
  refine iSup₂_le fun i hi => ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  refine Submodule.mem_iSup_of_mem ⟨0, by omega⟩ (Submodule.mem_iSup_of_mem rfl ?_)
  exact ⟨Φ z, hinv ⟨z, hz, rfl⟩, (hX i _ hi rfl z).symm⟩

end BlockCompatible

/-- **Retractions.** Maps of Hochschild classes in both directions that are compatible with the
block, homogeneous, inverse to each other up to a compatible homotopy and commute with the
differentials up to a unit identify the reduced block homologies. -/
theorem nonempty_reducedBlockHomology_equiv_of_retract
    (Φ : M.HochschildTotal (outsideBlock n r) →ₗ[k] N.HochschildTotal (outsideBlock m r))
    (Ψ : N.HochschildTotal (outsideBlock m r) →ₗ[k] M.HochschildTotal (outsideBlock n r))
    (H : M.HochschildTotal (outsideBlock n r) →ₗ[k] M.HochschildTotal (outsideBlock n r))
    (hΦ : BlockCompatible M N r Φ) (hΨ : BlockCompatible N M r Ψ) (hH : BlockCompatible M M r H)
    (c : kˣ)
    (hdΦ : ∀ x, N.hochschildDifferential _ (Φ x) =
      (c : k) • Φ (M.hochschildDifferential _ x))
    (hdΨ : ∀ y, Ψ (N.hochschildDifferential _ y) =
      (c : k) • M.hochschildDifferential _ (Ψ y))
    (hΦΨ : ∀ y, Φ (Ψ y) = y)
    (hΨΦ : ∀ x, Ψ (Φ x) - x =
      M.hochschildDifferential _ (H x) + H (M.hochschildDifferential _ x))
    {u v w : ℤ}
    (hmemΦ : ∀ a j b, ∀ x ∈ M.hochschildPiece (outsideBlock n r) a j b,
      Φ x ∈ N.hochschildPiece (outsideBlock m r) (a + u) (j + v) (b + w))
    (hmemΨ : ∀ a j b, ∀ y ∈ N.hochschildPiece (outsideBlock m r) (a + u) (j + v) (b + w),
      Ψ y ∈ M.hochschildPiece (outsideBlock n r) a j b)
    (a j b : ℤ) :
    Nonempty (ReducedBlockHomology M r a j b ≃ₗ[k]
      ReducedBlockHomology N r (a + u) (j + v) (b + w)) := by
  have hC : ∀ x ∈ blockCycles M r a j b, Φ x ∈ blockCycles N r (a + u) (j + v) (b + w) :=
    fun x hx => ⟨⟨hmemΦ a j b x hx.1.1, hΦ.1 ⟨x, hx.1.2, rfl⟩⟩, Submodule.mem_comap.mpr <| by
      rw [hdΦ]
      exact Submodule.smul_mem _ _ (hΦ.2 ⟨_, hx.2, rfl⟩)⟩
  have hC' : ∀ y ∈ blockCycles N r (a + u) (j + v) (b + w), Ψ y ∈ blockCycles M r a j b :=
    fun y hy => ⟨⟨hmemΨ a j b y hy.1.1, hΨ.1 ⟨y, hy.1.2, rfl⟩⟩, Submodule.mem_comap.mpr <| by
      rw [← Submodule.smul_mem_iff_of_isUnit (blockMultiples M r) c.isUnit, ← hdΨ]
      exact hΨ.2 ⟨_, hy.2, rfl⟩⟩
  have hB : ∀ x ∈ blockBoundaries M r, Φ x ∈ blockBoundaries N r := by
    intro x hx
    obtain ⟨_, ⟨z, hz, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right (hΦ.2 ⟨y, hy, rfl⟩))
    refine ⟨((c⁻¹ : kˣ) : k) • Φ z, Submodule.smul_mem _ _ (hΦ.1 ⟨z, hz, rfl⟩), ?_⟩
    rw [map_smul, hdΦ, smul_smul, Units.inv_mul, one_smul]
  have hB' : ∀ y ∈ blockBoundaries N r, Ψ y ∈ blockBoundaries M r := by
    intro y hy
    obtain ⟨_, ⟨z, hz, rfl⟩, x, hx, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right (hΨ.2 ⟨x, hx, rfl⟩))
    exact ⟨(c : k) • Ψ z, Submodule.smul_mem _ _ (hΨ.1 ⟨z, hz, rfl⟩), by rw [map_smul, hdΨ]⟩
  let F : ReducedBlockHomology M r a j b →ₗ[k]
      ReducedBlockHomology N r (a + u) (j + v) (b + w) :=
    Submodule.mapQ _ _ (Φ.restrict hC) fun x hx => hB x.1 hx
  let G : ReducedBlockHomology N r (a + u) (j + v) (b + w) →ₗ[k]
      ReducedBlockHomology M r a j b :=
    Submodule.mapQ _ _ (Ψ.restrict hC') fun y hy => hB' y.1 hy
  refine ⟨LinearEquiv.ofLinearMap F G (LinearMap.ext fun y => ?_) (LinearMap.ext fun x => ?_)⟩
  · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    exact congrArg Submodule.Quotient.mk (Subtype.ext (hΦΨ y.1))
  · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    refine (Submodule.Quotient.eq _).mpr ?_
    change Ψ (Φ x.1) - x.1 ∈ blockBoundaries M r
    rw [hΨΦ]
    exact add_mem (Submodule.mem_sup_left ⟨_, hH.1 ⟨_, x.2.1.2, rfl⟩, rfl⟩)
      (Submodule.mem_sup_right (hH.2 ⟨_, x.2.2, rfl⟩))

end Compatible

section Twist

variable {n m : ℕ} {X Y : BimoduleComplex k n} (φ : TwistMap X Y) {N : BimoduleComplex k m}
  {r : ℕ}

/-- **A split injective twisting map.** If on Hochschild classes the twisting map `D` of a
twisted direct sum `X ⊕ Y` has a compatible retraction `R` and a complement `N`, included by `s`
and projected onto by `P`, then the twisted direct sum has the reduced block homology of `N`. -/
theorem nonempty_reducedBlockHomology_twist_equiv
    (P : Y.HochschildTotal (outsideBlock n r) →ₗ[k] N.HochschildTotal (outsideBlock m r))
    (s : N.HochschildTotal (outsideBlock m r) →ₗ[k] Y.HochschildTotal (outsideBlock n r))
    (R : Y.HochschildTotal (outsideBlock n r) →ₗ[k] X.HochschildTotal (outsideBlock n r))
    (hP : BlockCompatible Y N r P) (hs : BlockCompatible N Y r s) (hR : BlockCompatible Y X r R)
    (c : kˣ)
    (hdP : ∀ y, N.hochschildDifferential _ (P y) = (c : k) • P (Y.hochschildDifferential _ y))
    (hds : ∀ z, s (N.hochschildDifferential _ z) = (c : k) • Y.hochschildDifferential _ (s z))
    (hdR : ∀ y, R (Y.hochschildDifferential _ y) + X.hochschildDifferential _ (R y) = 0)
    (hRD : ∀ x, R (hochschildHom _ X Y ⟨φ.toFun, φ.isBimodHom.mem_biHom⟩ x) = x)
    (hPD : ∀ x, P (hochschildHom _ X Y ⟨φ.toFun, φ.isBimodHom.mem_biHom⟩ x) = 0)
    (hPs : ∀ z, P (s z) = z)
    (hDR : ∀ y, hochschildHom _ X Y ⟨φ.toFun, φ.isBimodHom.mem_biHom⟩ (R y) + s (P y) = y)
    {u v w : ℤ}
    (hmemP : ∀ a j b, ∀ y ∈ Y.hochschildPiece (outsideBlock n r) a j b,
      P y ∈ N.hochschildPiece (outsideBlock m r) (a + u) (j + v) (b + w))
    (hmems : ∀ a j b, ∀ z ∈ N.hochschildPiece (outsideBlock m r) (a + u) (j + v) (b + w),
      s z ∈ Y.hochschildPiece (outsideBlock n r) a j b)
    (a j b : ℤ) :
    Nonempty (ReducedBlockHomology (twist X Y φ) r a j b ≃ₗ[k]
      ReducedBlockHomology N r (a + u) (j + v) (b + w)) := by
  let S := outsideBlock n r
  let Z := twist X Y φ
  let ιX : biHom X Z := ⟨twist.inl, twist.inl_isBimodHom.mem_biHom⟩
  let ιY : biHom Y Z := ⟨twist.inr, twist.inr_isBimodHom.mem_biHom⟩
  let pX : biHom Z X := ⟨twist.fst, twist.fst_isBimodHom.mem_biHom⟩
  let pY : biHom Z Y := ⟨twist.snd, twist.snd_isBimodHom.mem_biHom⟩
  let D := hochschildHom S X Y ⟨φ.toFun, φ.isBimodHom.mem_biHom⟩
  have hsum : ∀ z, hochschildHom S X Z ιX (hochschildHom S Z X pX z) +
      hochschildHom S Y Z ιY (hochschildHom S Z Y pY z) = z := fun z => by
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
    exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I =>
      twist.ext (show _ + (0 : X.carrier) = _ from add_zero _)
        (show (0 : Y.carrier) + _ = _ from zero_add _)))
  have hYY : ∀ y, hochschildHom S Z Y pY (hochschildHom S Y Z ιY y) = y := fun y => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    rfl
  have hdpY : ∀ z, hochschildHom S Z Y pY (Z.hochschildDifferential S z) =
      D (hochschildHom S Z X pX z) + Y.hochschildDifferential S (hochschildHom S Z Y pY z) :=
    fun z => by
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
    rfl
  have hdιY : ∀ y, Z.hochschildDifferential S (hochschildHom S Y Z ιY y) =
      hochschildHom S Y Z ιY (Y.hochschildDifferential S y) := fun y => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I =>
      twist.ext (show X.d 0 = (0 : X.carrier) from map_zero _)
        (show φ.toFun 0 + Y.d (y.1 I) = Y.d (y.1 I) by rw [map_zero, zero_add])))
  have hdιX : ∀ x, Z.hochschildDifferential S (hochschildHom S X Z ιX x) =
      hochschildHom S X Z ιX (X.hochschildDifferential S x) +
        hochschildHom S Y Z ιY (D x) := fun x => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I =>
      twist.ext (show X.d (x.1 I) = X.d (x.1 I) + 0 from (add_zero _).symm)
        (show φ.toFun (x.1 I) + Y.d 0 = 0 + φ.toFun (x.1 I) by
          rw [map_zero, add_zero, zero_add])))
  refine nonempty_reducedBlockHomology_equiv_of_retract (P ∘ₗ hochschildHom S Z Y pY)
    (hochschildHom S Y Z ιY ∘ₗ s) (-(hochschildHom S X Z ιX ∘ₗ R ∘ₗ hochschildHom S Z Y pY))
    (hP.comp (.hochschildHom pY)) (BlockCompatible.comp (.hochschildHom ιY) hs)
    (BlockCompatible.comp (.hochschildHom ιX) (hR.comp (.hochschildHom pY))).neg c
    (fun z => ?_) (fun y => ?_) (fun y => ?_) (fun z => ?_) ?_ ?_ a j b
  · simp only [LinearMap.comp_apply]
    rw [hdP, hdpY, map_add, hPD, zero_add]
  · simp only [LinearMap.comp_apply]
    rw [hds, map_smul, hdιY]
  · simp only [LinearMap.comp_apply]
    rw [hYY, hPs]
  · simp only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg]
    rw [hdιX, hdpY, map_add, hRD, map_add,
      eq_neg_of_add_eq_zero_left (hdR _), map_neg]
    have h := congrArg (hochschildHom S Y Z ιY) (hDR (hochschildHom S Z Y pY z))
    rw [map_add] at h
    conv_lhs => arg 2; rw [← hsum z]
    rw [← sub_eq_zero]
    linear_combination (norm := module) h
  · intro a j b z hz
    refine hmemP a j b _ ?_
    simpa using hochschildHom_mem_hochschildPiece S twist.snd_isBimodHom hz
  · intro a j b y hy
    simpa using hochschildHom_mem_hochschildPiece S twist.inr_isBimodHom (hmems a j b y hy)

/-- A map of classes that intertwines the operators of the variables of the block. -/
def BlockIntertwines {n m : ℕ} (M : BimoduleComplex k n) (N : BimoduleComplex k m) (r : ℕ)
    (Φ : M.HochschildTotal (outsideBlock n r) →ₗ[k] N.HochschildTotal (outsideBlock m r)) :
    Prop :=
  (∀ (i : Fin n) (i' : Fin m), i.val = i'.val → i.val < r → ∀ z,
      Φ (M.hochschildEnd _ ⟨M.theta i, M.theta_mem_biCentralizer i⟩ z) =
        N.hochschildEnd _ ⟨N.theta i', N.theta_mem_biCentralizer i'⟩ (Φ z)) ∧
    ∀ (i : Fin n) (i' : Fin m), i.val = 0 → i'.val = 0 → ∀ z,
      Φ (hochschildX M _ i z) = hochschildX N _ i' (Φ z)

/-- A map of bimodules intertwines the operators of the variables of the block on classes. -/
theorem blockIntertwines_hochschildHom {Y' : BimoduleComplex k n} (f : biHom Y Y') :
    BlockIntertwines Y Y' r (hochschildHom (outsideBlock n r) Y Y' f) :=
  ⟨fun i i' hii _ z => by
    obtain rfl : i = i' := Fin.ext hii
    exact hochschildHom_hochschildEnd _ f _ _ (biHom_theta f.2 i) z,
  fun i i' hi hi' z => by
    obtain rfl : i = i' := Fin.ext (hi.trans hi'.symm)
    exact hochschildHom_hochschildEnd _ f _ _ (f.2.1 i) z⟩

/-- **A complement of a twisting map.** If on classes the twisting map is injective and the
image of an intertwining homogeneous map is a complement of its image, the twisted direct sum has
the reduced block homology of the source of that map. -/
theorem nonempty_reducedBlockHomology_twist_equiv_of_complement (hr : 1 ≤ r) (hn : r ≤ n)
    (hm : r ≤ m)
    (s : N.HochschildTotal (outsideBlock m r) →ₗ[k] Y.HochschildTotal (outsideBlock n r))
    (hbij : Function.Bijective ((hochschildHom (outsideBlock n r) X Y
      ⟨φ.toFun, φ.isBimodHom.mem_biHom⟩).coprod s))
    (hs : BlockIntertwines N Y r s) (c : kˣ) (hc : (c : k) * c = 1)
    (hds : ∀ z, Y.hochschildDifferential _ (s z) = (c : k) • s (N.hochschildDifferential _ z))
    {p q : ℤ}
    (hmems : ∀ a j b, ∀ z ∈ N.hochschildPiece (outsideBlock m r) a j b,
      s z ∈ Y.hochschildPiece (outsideBlock n r) (a + p) j (b + q))
    (a j b : ℤ) :
    Nonempty (ReducedBlockHomology (twist X Y φ) r a j b ≃ₗ[k]
      ReducedBlockHomology N r (a - p) j (b - q)) := by
  let D := hochschildHom (outsideBlock n r) X Y ⟨φ.toFun, φ.isBimodHom.mem_biHom⟩
  obtain ⟨e, he⟩ : ∃ e : (X.HochschildTotal (outsideBlock n r) ×
      N.HochschildTotal (outsideBlock m r)) ≃ₗ[k] Y.HochschildTotal (outsideBlock n r),
      ∀ x v, e (x, v) = D x + s v :=
    ⟨LinearEquiv.ofBijective _ hbij, fun _ _ => rfl⟩
  let R := LinearMap.fst k _ _ ∘ₗ e.symm.toLinearMap
  let P := LinearMap.snd k _ _ ∘ₗ e.symm.toLinearMap
  have hpair : ∀ x v, e.symm (D x + s v) = (x, v) := fun x v =>
    e.symm_apply_eq.mpr (he x v).symm
  have hy : ∀ y, D (R y) + s (P y) = y := fun y =>
    (he _ _).symm.trans (e.apply_symm_apply y)
  have hR : ∀ x v, R (D x + s v) = x := fun x v => congrArg Prod.fst (hpair x v)
  have hP : ∀ x v, P (D x + s v) = v := fun x v => congrArg Prod.snd (hpair x v)
  have hD := blockIntertwines_hochschildHom (r := r) (Y := X)
    (⟨φ.toFun, φ.isBimodHom.mem_biHom⟩ : biHom X Y)
  have hPi : BlockIntertwines Y N r P :=
    ⟨fun i i' hii hi y => by
      have h : Y.hochschildEnd _ ⟨Y.theta i, Y.theta_mem_biCentralizer i⟩ y = _ :=
        congrArg _ (hy y).symm
      rw [map_add, ← hD.1 i i rfl hi, ← hs.1 i' i hii.symm (hii ▸ hi)] at h
      rw [h, hP],
    fun i i' hi hi' y => by
      have h : hochschildX Y (outsideBlock n r) i y = _ := congrArg _ (hy y).symm
      rw [map_add, ← hD.2 i i hi hi, ← hs.2 i' i hi' hi] at h
      rw [h, hP]⟩
  have hRi : BlockIntertwines Y X r R :=
    ⟨fun i i' hii hi y => by
      obtain rfl : i = i' := Fin.ext hii
      have h : Y.hochschildEnd _ ⟨Y.theta i, Y.theta_mem_biCentralizer i⟩ y = _ :=
        congrArg _ (hy y).symm
      rw [map_add, ← hD.1 i i rfl hi, ← hs.1 ⟨i.val, by omega⟩ i rfl hi] at h
      rw [h, hR],
    fun i i' hi hi' y => by
      obtain rfl : i = i' := Fin.ext (hi.trans hi'.symm)
      have h : hochschildX Y (outsideBlock n r) i y = _ := congrArg _ (hy y).symm
      rw [map_add, ← hD.2 i i hi hi, ← hs.2 ⟨0, by omega⟩ i rfl hi] at h
      rw [h, hR]⟩
  have hdD : ∀ x, Y.hochschildDifferential _ (D x) = -D (X.hochschildDifferential _ x) :=
    fun x => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I =>
      eq_neg_of_add_eq_zero_right (φ.anti (x.1 I))))
  have hd : ∀ y, Y.hochschildDifferential (outsideBlock n r) y =
      D (-X.hochschildDifferential _ (R y)) + s ((c : k) • N.hochschildDifferential _ (P y)) :=
    fun y => by
    rw [map_neg, ← hdD, map_smul, ← hds, ← map_add, hy]
  have hmemP : ∀ a j b, ∀ y ∈ Y.hochschildPiece (outsideBlock n r) a j b,
      P y ∈ N.hochschildPiece (outsideBlock m r) (a + -p) (j + 0) (b + -q) := by
    intro a j b y hy'
    let e₁ : (ℤ × ℤ × ℤ) ≃ (ℤ × ℤ × ℤ) :=
      Equiv.prodCongr (Equiv.refl ℤ) (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight 1))
    let e₂ : (ℤ × ℤ × ℤ) ≃ (ℤ × ℤ × ℤ) :=
      Equiv.prodCongr (Equiv.addRight p) (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight q))
    have h₁ := proj_apply_homogeneous (isInternal_hochschildPiece X _)
      (isInternal_hochschildPiece Y _) (f := D) e₁
      (fun i v hv => by
        have h := hochschildHom_mem_hochschildPiece (outsideBlock n r) φ.isBimodHom hv
        rwa [add_zero] at h) (a, j, b - 1) (R y)
    have h₂ := proj_apply_homogeneous (isInternal_hochschildPiece N _)
      (isInternal_hochschildPiece Y _) (f := s) e₂
      (fun i v hv => hmems _ _ _ v hv) (a + -p, j + 0, b + -q) (P y)
    rw [show e₁ (a, j, b - 1) = (a, j, b) by simp [e₁]] at h₁
    rw [show e₂ (a + -p, j + 0, b + -q) = (a, j, b) by simp [e₂]] at h₂
    have h₃ := congrArg (Internal.proj _ (isInternal_hochschildPiece Y _) (a, j, b)) (hy y)
    rw [map_add, h₁, h₂] at h₃
    replace h₃ := h₃.trans (Internal.proj_of_mem _ _ (i := (a, j, b)) hy')
    have h₄ := congrArg P h₃
    rw [hP] at h₄
    have h₅ := Internal.proj_mem _ (isInternal_hochschildPiece N (outsideBlock m r))
      (a + -p, j + 0, b + -q) (P y)
    rw [h₄] at h₅
    exact h₅
  have hres := nonempty_reducedBlockHomology_twist_equiv φ (N := N) P s R
    (.of_comm hn hr hPi.1 hPi.2 hm) (.of_comm hm hr hs.1 hs.2 hn)
    (.of_comm hn hr hRi.1 hRi.2 hn) c
    (fun y => by rw [hd y, hP, smul_smul, hc, one_smul])
    (fun z => by rw [hds, smul_smul, hc, one_smul])
    (fun y => by rw [hd y, hR, neg_add_cancel])
    (fun x => by simpa using hR x 0) (fun x => by simpa using hP x 0)
    (fun z => by simpa using hP 0 z) hy (u := -p) (v := 0) (w := -q) hmemP
    (fun a j b z hz => by
      have h := hmems _ _ _ z hz
      rwa [add_zero, neg_add_cancel_right, neg_add_cancel_right] at h) a j b
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, add_zero] at hres
  exact hres

/-- **A retraction of a twisting map.** If intertwining homogeneous maps `R` and `P` of classes
are together bijective, `R` undoes the twisting map and `P` kills it, the twisted direct sum has
the reduced block homology of the target of `P`. -/
theorem nonempty_reducedBlockHomology_twist_equiv_of_retraction (hr : 1 ≤ r) (hn : r ≤ n)
    (hm : r ≤ m)
    (R : Y.HochschildTotal (outsideBlock n r) →ₗ[k] X.HochschildTotal (outsideBlock n r))
    (P : Y.HochschildTotal (outsideBlock n r) →ₗ[k] N.HochschildTotal (outsideBlock m r))
    (hbij : Function.Bijective (R.prod P)) (hR : BlockIntertwines Y X r R)
    (hP : BlockIntertwines Y N r P) (c : kˣ)
    (hdP : ∀ y, N.hochschildDifferential _ (P y) = (c : k) • P (Y.hochschildDifferential _ y))
    (hdR : ∀ y, R (Y.hochschildDifferential _ y) + X.hochschildDifferential _ (R y) = 0)
    (hRD : ∀ x, R (hochschildHom _ X Y ⟨φ.toFun, φ.isBimodHom.mem_biHom⟩ x) = x)
    (hPD : ∀ x, P (hochschildHom _ X Y ⟨φ.toFun, φ.isBimodHom.mem_biHom⟩ x) = 0)
    {p q u v w : ℤ}
    (hmemR : ∀ a j b, ∀ y ∈ Y.hochschildPiece (outsideBlock n r) a j b,
      R y ∈ X.hochschildPiece (outsideBlock n r) (a + p) j (b + q))
    (hmemP : ∀ a j b, ∀ y ∈ Y.hochschildPiece (outsideBlock n r) a j b,
      P y ∈ N.hochschildPiece (outsideBlock m r) (a + u) (j + v) (b + w))
    (a j b : ℤ) :
    Nonempty (ReducedBlockHomology (twist X Y φ) r a j b ≃ₗ[k]
      ReducedBlockHomology N r (a + u) (j + v) (b + w)) := by
  obtain ⟨e, he⟩ : ∃ e : Y.HochschildTotal (outsideBlock n r) ≃ₗ[k]
      (X.HochschildTotal (outsideBlock n r) × N.HochschildTotal (outsideBlock m r)),
      ∀ y, e y = (R y, P y) := ⟨LinearEquiv.ofBijective _ hbij, fun _ => rfl⟩
  let s := e.symm.toLinearMap ∘ₗ LinearMap.inr k _ _
  have hs : ∀ z, (R (s z), P (s z)) = (0, z) := fun z =>
    (he (s z)).symm.trans (e.apply_symm_apply (0, z))
  have hRs : ∀ z, R (s z) = 0 := fun z => congrArg Prod.fst (hs z)
  have hPs : ∀ z, P (s z) = z := fun z => congrArg Prod.snd (hs z)
  have hext : ∀ y y', R y = R y' → P y = P y' → y = y' := fun y y' h₁ h₂ =>
    e.injective (by rw [he, he, h₁, h₂])
  refine nonempty_reducedBlockHomology_twist_equiv φ P s R
    (.of_comm hn hr hP.1 hP.2 hm)
    (.of_comm hm hr (fun i i' hii hi z => hext _ _
        (by rw [hRs, hR.1 i' i' rfl (hii ▸ hi), hRs, map_zero])
        (by rw [hPs, hP.1 i' i hii.symm (hii ▸ hi), hPs]))
      (fun i i' hi hi' z => hext _ _
        (by rw [hRs, hR.2 i' i' hi' hi', hRs, map_zero])
        (by rw [hPs, hP.2 i' i hi' hi, hPs])) hn)
    (.of_comm hn hr hR.1 hR.2 hn) c hdP
    (fun z => hext _ _
      (by rw [hRs, map_smul, eq_neg_of_add_eq_zero_left (hdR _), hRs, map_zero, neg_zero,
        smul_zero])
      (by rw [hPs, map_smul, ← hdP, hPs]))
    hdR hRD hPD hPs
    (fun y => hext _ _ (by rw [map_add, hRD, hRs, add_zero])
      (by rw [map_add, hPD, hPs, zero_add]))
    hmemP ?_ a j b
  intro a j b z hz
  let e₁ : (ℤ × ℤ × ℤ) ≃ (ℤ × ℤ × ℤ) :=
    Equiv.prodCongr (Equiv.addRight p) (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight q))
  let e₂ : (ℤ × ℤ × ℤ) ≃ (ℤ × ℤ × ℤ) :=
    Equiv.prodCongr (Equiv.addRight u) (Equiv.prodCongr (Equiv.addRight v) (Equiv.addRight w))
  have h₁ := proj_apply_homogeneous (isInternal_hochschildPiece Y _)
    (isInternal_hochschildPiece X _) (f := R) e₁ (fun i y hy => hmemR _ _ _ y hy) (a, j, b) (s z)
  have h₂ := proj_apply_homogeneous (isInternal_hochschildPiece Y _)
    (isInternal_hochschildPiece N _) (f := P) e₂ (fun i y hy => hmemP _ _ _ y hy) (a, j, b) (s z)
  rw [hRs, map_zero] at h₁
  rw [hPs] at h₂
  replace h₂ := (Internal.proj_of_mem _ (isInternal_hochschildPiece N _) (i := e₂ (a, j, b))
    hz).symm.trans h₂
  have h₃ := hext (Internal.proj _ (isInternal_hochschildPiece Y _) (a, j, b) (s z)) (s z)
    (h₁.symm.trans (hRs z).symm) (h₂.symm.trans (hPs z).symm)
  have h₄ := Internal.proj_mem _ (isInternal_hochschildPiece Y (outsideBlock n r))
    (a, j, b) (s z)
  rw [h₃] at h₄
  exact h₄

end Twist

end FurtherTheory
