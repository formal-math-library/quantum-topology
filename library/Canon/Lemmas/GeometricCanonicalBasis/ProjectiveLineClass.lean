import Canon.Lemmas.GeometricCanonicalBasis.ContractibleMorphism
import Canon.Lemmas.GeometricCanonicalBasis.Duality.PuncturedLine
import Canon.Lemmas.GeometricCanonicalBasis.GluedClass
import Canon.Lemmas.GeometricCanonicalBasis.Kummer.KummerExtension

/-!
# The cohomology of projective lines

A projective line over a scheme over `k` is covered by two affine lines whose intersection is a
punctured line. So the Kummer class gives a class of degree two on the projective line over `k` by
the Mayer-Vietoris sequence. Together with `1` it is a basis of the cohomology of every projective
line over a scheme over `k`.

## Main results

* `exists_isClassBasis`: the class of degree two.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry LaurentPolynomial Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

open AdicComplex

/-- A basis over `L` from a composition with a morphism of degree one. -/
theorem isShiftedBasis_comp {D : Type*} [Category* D] [Preadditive D] [HasBinaryBiproducts D]
    [HasShift D ℤ] {L Q N : D} {v : L ⟶ Q} {d : ShiftedHom L N (1 : ℤ)} {δ : ShiftedHom N Q (1 : ℤ)}
    (h : IsIso (biprod.desc ((v⟦(1 : ℤ)⟧' )⟦(1 : ℤ)⟧' ) (d ≫ δ⟦(1 : ℤ)⟧' ))) :
    IsShiftedBasis v (d.comp δ (by rfl : (1 : ℤ) + 1 = 2)) := by
  let e (K : D) := (shiftFunctorAdd' D (1 : ℤ) 1 2 rfl).app K
  have h₁ : biprod.desc (v⟦(2 : ℤ)⟧' ) (d.comp δ (by rfl : (1 : ℤ) + 1 = 2)) =
      (biprod.mapIso (e L) (Iso.refl L)).hom ≫
        biprod.desc ((v⟦(1 : ℤ)⟧' )⟦(1 : ℤ)⟧' ) (d ≫ δ⟦(1 : ℤ)⟧' ) ≫ (e Q).inv := by
    refine biprod.hom_ext' _ _ ?_ ?_
    · rw [biprod.inl_desc, biprod.mapIso_hom, biprod.inl_map_assoc, biprod.inl_desc_assoc,
        ← Category.assoc, Iso.eq_comp_inv]
      exact (shiftFunctorAdd' D (1 : ℤ) 1 2 rfl).hom.naturality v
    · simp [ShiftedHom.comp, e]
  rw [IsShiftedBasis, h₁]
  exact .comp_isIso' (Iso.isIso_hom _) (.comp_isIso' h (Iso.isIso_inv _))

/-! ### The two affine lines -/

namespace ProjectiveLine

variable {ℓ : ℕ} [Fact ℓ.Prime] {S P T Y W W' : Scheme.{u}} {f : P ⟶ S} (L : ProjectiveLine f)

/-- The inclusion of the first affine line is quasi-compact. -/
theorem quasiCompact_z : QuasiCompact L.z := by
  have := L.isProper
  have : QuasiCompact (L.z ≫ f) := L.z_comp ▸ inferInstance
  exact .of_comp L.z f

/-- The intersection of the two affine lines is compatible with base change. -/
theorem exists_isPullback_baseChange {s : T ⟶ S} {g : Y ⟶ P} {f' : Y ⟶ T} (sq : IsPullback g f' f s)
    {a b : W ⟶ 𝔸(PUnit.{u + 1}; S)} (h : IsPullback a b L.z L.w) {a' b' : W' ⟶ 𝔸(PUnit.{u + 1}; T)}
    (h' : IsPullback a' b' (L.baseChange sq).z (L.baseChange sq).w) :
    ∃ y : W' ⟶ W, y ≫ a = a' ≫ AffineSpace.map _ s ∧ y ≫ b = b' ≫ AffineSpace.map _ s ∧
      IsPullback y (a' ≫ 𝔸(PUnit.{u + 1}; T) ↘ T) (a ≫ 𝔸(PUnit.{u + 1}; S) ↘ S) s := by
  let m := AffineSpace.map PUnit.{u + 1} s
  have hz : IsPullback m (L.baseChange sq).z L.z g := isPullback_liftLine sq L.z_comp
  have hw : IsPullback m (L.baseChange sq).w L.w g := isPullback_liftLine sq L.w_comp
  let y := h.lift (a' ≫ m) (b' ≫ m) (by
    rw [Category.assoc, hz.w, h'.w_assoc, Category.assoc, hw.w])
  have hya : y ≫ a = a' ≫ m := h.lift_fst _ _ _
  have hyb : y ≫ b = b' ≫ m := h.lift_snd _ _ _
  refine ⟨y, hya, hyb, ?_⟩
  have h₁ : IsPullback (y ≫ b) a' L.w (m ≫ L.z) := by
    rw [hyb, hz.w]
    exact h'.flip.paste_horiz hw
  exact (IsPullback.of_right h₁ hya h.flip).paste_vert (AffineSpace.isPullback_map _)

/-- The Mayer-Vietoris triangle of the two affine lines. -/
theorem exists_triangle {a b : W ⟶ 𝔸(PUnit.{u + 1}; S)} (h : IsPullback a b L.z L.w) :
    ∃ δ, Triangle.mk (biprod.lift (constantUnit ℓ L.z) (constantUnit ℓ L.w))
      (biprod.desc (directMap a rfl) (-directMap b h.w.symm)) δ ∈ distTriang (AdicComplex ℓ P) := by
  have := L.quasiCompact_z
  have : QuasiCompact L.w := L.symm.quasiCompact_z
  exact exists_triangle_constantUnit h (fun x ↦ (L.range_union ▸ Set.mem_univ x : x ∈ _ ∪ _)) _ _

end ProjectiveLine

/-! ### The class -/

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [IsAlgClosed k]

/-- **The cohomology of projective lines.** There is a class on the projective line over `k` that
together with `1` is a basis of the cohomology of every projective line that is obtained by base
change. -/
theorem exists_isClassBasis (hℓ : (ℓ : k) ≠ 0) {P₀ : Scheme.{u}} {f₀ : P₀ ⟶ Spec (.of k)}
    (L : ProjectiveLine f₀) : ∃ h : ShiftedHom (constant ℓ P₀) (constant ℓ P₀) (2 : ℤ),
      ∀ {S P : Scheme.{u}} (s : S ⟶ Spec (.of k)) (f : P ⟶ S) (g : P ⟶ P₀), IsPullback g f f₀ s →
        IsClassBasis f (pullbackClass g h) := by
  have hab := IsPullback.of_hasPullback L.z L.w
  obtain ⟨y₀, hy₀⟩ := exists_isPullback_laurent (𝟙 (Spec (.of k))) (pullback.fst L.z L.w) (by
    rw [range_eq_preimage_of_isPullback hab.flip, ← L.preimage_opensRange]
    rfl)
  obtain ⟨c, hc⟩ := exists_kummerClass (k := k) hℓ
  obtain ⟨δ, hδ⟩ := L.exists_triangle (ℓ := ℓ) hab
  refine ⟨gluedClass δ (pullbackClass y₀ c), fun {S P} s f g sq ↦ ?_⟩
  obtain ⟨W, a', b', h'⟩ : ∃ (W : Scheme.{u}) (a' b' : W ⟶ 𝔸(PUnit.{u + 1}; S)),
    IsPullback a' b' (L.baseChange sq).z (L.baseChange sq).w := ⟨_, _, _, .of_hasPullback _ _⟩
  obtain ⟨y, hya, hyb, hy⟩ := L.exists_isPullback_baseChange sq hab h'
  obtain ⟨δ', hδ'⟩ := (L.baseChange sq).exists_triangle (ℓ := ℓ) h'
  have hz := ProjectiveLine.liftLine_fst sq L.z_comp
  have hW : (a' ≫ (L.baseChange sq).z) ≫ g = y ≫ pullback.fst L.z L.w ≫ L.z := by
    rw [Category.assoc, ← Category.assoc y, hya, Category.assoc]
    exact congrArg (a' ≫ ·) hz
  rw [pullbackClass_gluedClass hW (comp_shift_constantUnit hδ hδ' g hz
    (ProjectiveLine.liftLine_fst sq L.w_comp) hW hya hyb), pullbackClass_comp]
  let q := 𝔸(PUnit.{u + 1}; S) ↘ S
  have wz : (L.baseChange sq).z ≫ f = q := (L.baseChange sq).z_comp
  have ww : (L.baseChange sq).w ≫ f = q := (L.baseChange sq).w_comp
  have wk : (a' ≫ (L.baseChange sq).z) ≫ f = a' ≫ q := by rw [Category.assoc, wz]
  have wb : b' ≫ q = a' ≫ q := by rw [← wk, h'.w, Category.assoc, ww]
  have h₁ := triangle_directMap hδ' wz ww wk rfl wb
  have h₂ := hy.paste_horiz hy₀.flip
  rw [Category.comp_id] at h₂
  have h₂ := hc h₂.flip
  have h₃ := isIso_constantUnit_line hℓ s
  have h₄ : IsIso (constantUnit ℓ f ≫ directMap (L.baseChange sq).z wz) := by
    rwa [constantUnit_directMap]
  have h₅ : IsIso (constantUnit ℓ f ≫ directMap (L.baseChange sq).w ww) := by
    rwa [constantUnit_directMap]
  have h₆ : constantUnit ℓ f ≫ directMap (L.baseChange sq).z wz ≫ directMap a' rfl =
      constantUnit ℓ (a' ≫ q) := by
    rw [← Category.assoc, constantUnit_directMap, constantUnit_directMap]
  rw [IsClassBasis, IsShiftedBasis, ← h₆] at h₂
  rw [IsClassBasis, constantUnit_comp_map_gluedClass _ _ wk, ← h₆]
  exact (congrArg (IsShiftedBasis _) (Category.assoc _ _ _)).mp
    (isShiftedBasis_comp (isIso_biprod_desc_of_square h₁ h₂))

end ComparisonTheorems.GeometricCanonicalBasis
