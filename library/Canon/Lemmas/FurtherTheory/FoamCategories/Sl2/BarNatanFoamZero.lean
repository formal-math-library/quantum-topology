/-
Bar-Natan's relations for sl2 foams with vanishing parameter.
-/
import Canon.FoamCategories.Sl2.BarNatan
import Canon.Lemmas.Bicategory.PresentedSubst
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.DottedFunctions
import Canon.Lemmas.FoamCategories.Kirby.DiskTorsionFree
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweKLR
import Canon.Lemmas.FoamCategories.Sl2.StateSpace

/-!
# Bar-Natan's relations with vanishing parameter

In Bar-Natan's category every dotted surface in place of a sheet is a combination of the plain and
the dotted sheet, and every closed one a multiple of the empty surface. Replacing the surfaces by
these combinations turns foams with dotted surfaces into foams between ladders and respects all
relations, so the dotted surfaces identify two combinations of foams between ladders exactly when
these agree with vanishing parameter.

* `FurtherTheory.BarNatan.value`: the combination of foams that a dotted surface is.
* `FurtherTheory.BarNatan.ladderFoam_mem_surfaceIdeal_iff`: foams between ladders vanish with the
  dotted surfaces exactly when they vanish with the parameter.
* `FurtherTheory.BarNatan.satisfiesBarNatan_iff`: an equality satisfies Bar-Natan's relations
  exactly when it holds wherever foams agree with vanishing parameter.
* `FurtherTheory.BarNatan.satisfiesBarNatan_foamZero`: foams with vanishing parameter satisfy
  Bar-Natan's relations.
-/

open BarNatan CategoryTheory FoamCat.Sl2 PresentedBicategory

noncomputable section

namespace FurtherTheory.BarNatan

/-! ### Dotted surfaces in Bar-Natan's category -/

/-- The cylinder over the empty curve is a family of disks, namely none. -/
theorem id_threeDottedSphere : DottedCobordism.id threeDottedSphere.2.1 =
    DottedCobordism.disks _ _ (fun _ => 0) fun _ _ _ => rfl := by
  decide

/-- The sheet over an arc is a disk. -/
theorem id_dottedSheet : DottedCobordism.id dottedSheet.2.1 =
    DottedCobordism.disks _ _ (fun _ => 0) fun _ _ _ => rfl := by
  decide

/-- The dotted sheet is a disk with one dot. -/
theorem dottedSheet_eq_disks : dottedSheet.2.2 =
    DottedCobordism.disks _ _ (fun _ => 1) fun _ _ _ => rfl := by
  decide

variable {s : Σ (k : ℕ) (O : Smoothing k), DottedCobordism O O}

/-- The families of disks with at most one dot each are the plain and the dotted sheet, and the
empty surface. -/
theorem eq_of_isDisks (hs : s = threeDottedSphere ∨ s = dottedSheet)
    {D : DottedCobordism s.2.1 s.2.1} (hD : D.IsDisks) : D = .id _ ∨ D = s.2.2 := by
  obtain ⟨δ, hδ, h1, rfl⟩ := (DottedCobordism.isDisks_iff D).1 hD
  rcases hs with rfl | rfl
  · have : IsEmpty (Port threeDottedSphere.2.1 threeDottedSphere.2.1) := ⟨by decide⟩
    obtain rfl : δ = fun _ => 0 := Subsingleton.elim _ _
    exact Or.inl id_threeDottedSphere.symm
  · obtain ⟨n, rfl⟩ : ∃ n, δ = fun _ => n :=
      ⟨δ (Sum.inl ⟨0, two_pos⟩), funext fun x => hδ _ _
        ((by decide : ∀ x y, dottedSheet.2.1.OnCircle dottedSheet.2.1 x y) _ _)⟩
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 (h1 (Sum.inl ⟨0, two_pos⟩))
    · exact Or.inl id_dottedSheet.symm
    · exact Or.inr dottedSheet_eq_disks.symm

/-- Every surface over the empty curve is a multiple of the empty surface, and every surface with
the boundary of a sheet is a combination of the plain and the dotted sheet, in Bar-Natan's category
and for any other function that respects the relations. -/
theorem exists_eq_zsmul (hs : s = threeDottedSphere ∨ s = dottedSheet) {M : Type*} [AddCommGroup M]
    {f : DottedCobordism s.2.1 s.2.1 → M} (hf : DottedFunction f)
    (C : DottedCobordism s.2.1 s.2.1) :
    ∃ c : ℤ × ℤ, Cob3Dotl.homMk ℤ C = c.1 • 𝟙 (Cob3Dotl.of ℤ s.2.1) + c.2 • Cob3Dotl.homMk ℤ s.2.2 ∧
      f C = c.1 • f (.id _) + c.2 • f s.2.2 := by
  have h := ((dottedFunction_homMk ℤ).prod hf).mem_closure C
  suffices H : ∀ x ∈ AddSubgroup.closure {x | ∃ D : DottedCobordism s.2.1 s.2.1,
      D.IsDisks ∧ (Cob3Dotl.homMk ℤ D, f D) = x}, ∃ c : ℤ × ℤ,
        x = c.1 • (𝟙 (Cob3Dotl.of ℤ s.2.1), f (.id _)) + c.2 • (Cob3Dotl.homMk ℤ s.2.2, f s.2.2) by
    obtain ⟨c, hc⟩ := H _ h
    exact ⟨c, congrArg Prod.fst hc, congrArg Prod.snd hc⟩
  intro x hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rcases eq_of_isDisks hs hD with rfl | rfl
    · exact ⟨(1, 0), by rw [Cob3Dotl.homMk_id]; module⟩
    · exact ⟨(0, 1), by module⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, by rw [Prod.fst_add, Prod.snd_add]; module⟩
  | neg x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨-c, by rw [Prod.fst_neg, Prod.snd_neg]; module⟩

/-- Components with more than one dot vanish. -/
theorem homMk_comp_self (hs : s = threeDottedSphere ∨ s = dottedSheet) :
    Cob3Dotl.homMk ℤ s.2.2 ≫ Cob3Dotl.homMk ℤ s.2.2 = 0 := by
  rw [Cob3Dotl.homMk_comp]
  rcases hs with rfl | rfl
  · exact Cob3Dotl.homMk_eq_zero_of_two_le_closed ℤ _ (0, 3) (by decide) (by decide)
  · exact Cob3Dotl.homMk_eq_zero_of_two_le_dots ℤ _ (Sum.inl ⟨0, two_pos⟩) (by decide)

/-- Multiples by an integer and by its image in the coefficients agree. -/
theorem cast_smul_hom (R : Type) [CommRing R] {k : ℕ} {X Y : Cob3Dotl R k} (n : ℤ) (f : X ⟶ Y) :
    (n : R) • f = n • f :=
  Int.cast_smul_eq_zsmul R n f

/-- No multiple of a family of disks with equally many dots vanishes. -/
theorem eq_zero_of_zsmul_disks {k n : ℕ} {O O' : Smoothing k} (hn : n ≤ 1) {a : ℤ}
    (h : a • Cob3Dotl.homMk ℤ (DottedCobordism.disks O O' (fun _ => n) fun _ _ _ => rfl) = 0) :
    a = 0 :=
  FoamCat.smul_homMk_disks_eq_zero _ _ ℤ (fun _ => hn) ((cast_smul_hom ℤ a _).trans h)

/-- The plain and the dotted sheet are independent, and no multiple of the empty surface
vanishes. -/
theorem eq_zero_of_homMk_eq_zero (hs : s = threeDottedSphere ∨ s = dottedSheet) {a b : ℤ}
    (h : a • 𝟙 (Cob3Dotl.of ℤ s.2.1) + b • Cob3Dotl.homMk ℤ s.2.2 = 0) :
    a = 0 ∧ (s = dottedSheet → b = 0) := by
  rcases hs with rfl | rfl
  · rw [Cob3Dotl.homMk_eq_zero_of_two_le_closed ℤ _ (0, 3) (by decide) (by decide), smul_zero,
      add_zero, ← Cob3Dotl.homMk_id, id_threeDottedSphere] at h
    exact ⟨eq_zero_of_zsmul_disks zero_le_one h,
      fun h => absurd (congrArg Sigma.fst h) (by decide)⟩
  · have h' := congrArg (· ≫ Cob3Dotl.homMk ℤ dottedSheet.2.2) h
    simp only [Preadditive.add_comp, Preadditive.zsmul_comp, Category.id_comp,
      homMk_comp_self (Or.inr rfl), smul_zero, add_zero, Limits.zero_comp] at h'
    rw [dottedSheet_eq_disks] at h'
    obtain rfl := eq_zero_of_zsmul_disks le_rfl h'
    rw [zero_smul, zero_add, dottedSheet_eq_disks] at h
    exact ⟨rfl, fun _ => eq_zero_of_zsmul_disks le_rfl h⟩

/-! ### The elementary foam at a place -/

variable {m : ℕ} (p : Place m)

/-- An elementary foam over its own region. -/
theorem foamCell_gen (g : Gen m) :
    foamCell g.reg [] g.1.2.2.2 [] = FreeAlgebra.ι ℤ ([], g, []) := by
  unfold foamCell
  exact dif_pos g.2

/-- An elementary foam goes between its words. -/
theorem ι_mem_foamCells (g : Gen m) :
    (FreeAlgebra.ι ℤ ([], g, []) : Cell m) ∈ foamCells g.reg g.dom g.cod := by
  rw [← foamCell_gen]
  exact foamCell_mem_of_eq (List.append_nil _) (List.append_nil _)

/-- Two dots on a rung vanish with the parameter. -/
theorem rungDot_sq_mem_zeroIdeal (a : Step m) (x : Option (Labels m)) :
    foamCell x [] (.rungDot a) [] * foamCell x [] (.rungDot a) [] ∈
      zeroIdeal x [.single a] [.single a] := by
  have hp := whisk_mem_ideal (R := relationsZero) (a := x) [] [Rung.single a] param_mem_zeroIdeal
  rw [whisk_foamCell] at hp
  simpa using add_mem (foamIdeal_le_zeroIdeal (rungDot_sq (x := x) a)) hp

/-- The places are the parameters and the dots. At all of them the square of the elementary foam
vanishes with the parameter, and at a parameter the foam itself does. -/
theorem place_cases :
    FreeAlgebra.ι ℤ ([], p.1, []) * FreeAlgebra.ι ℤ ([], p.1, []) ∈
        zeroIdeal p.1.reg p.1.dom p.1.cod ∧
      (p.shape = threeDottedSphere ∧
          FreeAlgebra.ι ℤ ([], p.1, []) ∈ zeroIdeal p.1.reg p.1.dom p.1.cod ∨
        p.shape = dottedSheet) := by
  unfold Place.shape
  rw [← foamCell_gen]
  obtain ⟨⟨⟨ℓ, lo, hi, g⟩, hg⟩, hp⟩ := p
  cases g
  case param => exact ⟨mul_mem_ideal_of_mem_cells param_mem_zeroIdeal (foamCell_mem_of_eq rfl rfl),
    Or.inl ⟨rfl, param_mem_zeroIdeal⟩⟩
  case dot j =>
    have h := add_mem (foamIdeal_le_zeroIdeal (dot_sq j rfl hg.2.2)) param_mem_zeroIdeal
    rw [sub_add_cancel] at h
    exact ⟨h, Or.inr rfl⟩
  case rungDot a => exact ⟨rungDot_sq_mem_zeroIdeal a _, Or.inr rfl⟩
  case exchange a b =>
    simp only [Gen.dom, Gen.cod, Piece.dom, Piece.cod, List.cons.injEq, Rung.single.injEq] at hp
    exact absurd (congrArg Prod.snd hp.1) hg.2.2
  all_goals simp [Gen.dom, Gen.cod, Piece.dom, Piece.cod] at hp

/-- The surface at a place is the sphere with three dots or the dotted sheet. -/
theorem shape_cases : p.shape = threeDottedSphere ∨ p.shape = dottedSheet :=
  (place_cases p).2.imp_left And.left

/-! ### The values of dotted surfaces -/

/-- The coefficients of a surface at a place in the plain surface and in `Place.shape`. -/
def coords (C : p.Surface) : ℤ × ℤ :=
  (exists_eq_zsmul (shape_cases p) (dottedFunction_homMk ℤ) C).choose

/-- A surface is the combination with its coefficients. -/
theorem homMk_eq_coords (C : p.Surface) :
    Cob3Dotl.homMk ℤ C = (coords p C).1 • 𝟙 (Cob3Dotl.of ℤ p.curve) +
      (coords p C).2 • Cob3Dotl.homMk ℤ p.shape.2.2 :=
  (exists_eq_zsmul (shape_cases p) (dottedFunction_homMk ℤ) C).choose_spec.1

/-- The combination of the identity foam and the elementary foam at a place that a surface is. -/
def value (C : p.Surface) : Cell m :=
  (coords p C).1 • 1 + (coords p C).2 • FreeAlgebra.ι ℤ ([], p.1, [])

/-- With vanishing parameter the value of a surface is given by any of its coefficients. -/
theorem value_sub_mem_zeroIdeal {C : p.Surface} {a b : ℤ}
    (h : Cob3Dotl.homMk ℤ C =
      a • 𝟙 (Cob3Dotl.of ℤ p.curve) + b • Cob3Dotl.homMk ℤ p.shape.2.2) :
    value p C - (a • 1 + b • FreeAlgebra.ι ℤ ([], p.1, [])) ∈
      zeroIdeal p.1.reg p.1.dom p.1.cod := by
  obtain ⟨ha, hb⟩ := eq_zero_of_homMk_eq_zero (shape_cases p) (a := (coords p C).1 - a)
    (b := (coords p C).2 - b) (by
      rw [← sub_eq_zero.2 ((homMk_eq_coords p C).symm.trans h)]
      module)
  have e : value p C - (a • 1 + b • FreeAlgebra.ι ℤ ([], p.1, [])) =
      ((coords p C).2 - b) • FreeAlgebra.ι ℤ ([], p.1, []) := by
    rw [value, sub_eq_zero.1 ha]
    module
  rw [e]
  rcases (place_cases p).2 with ⟨-, h⟩ | h
  · exact Submodule.smul_mem _ _ h
  · rw [hb h, zero_smul]
    exact zero_mem _

/-- The foams between ladders that replace the elementary foams and the dotted surfaces. -/
def replacement : SurfaceGen m → Cell m :=
  Sum.elim (fun g => FreeAlgebra.ι ℤ ([], g, [])) fun s => value s.1 s.2

/-- A surface is replaced by foams between the same ladders. -/
theorem replacement_mem_foamCells (s : SurfaceGen m) :
    replacement s ∈ foamCells s.gen.reg s.gen.dom s.gen.cod := by
  rcases s with g | ⟨p, C⟩
  · exact ι_mem_foamCells g
  · exact add_mem (Submodule.smul_mem _ _ (one_mem_cells_of_eq _ p.2))
      (Submodule.smul_mem _ _ (ι_mem_foamCells p.1))

/-- Foams between ladders are not changed. -/
theorem subst_replacement_ladderFoam (ρ : Cell m) : subst replacement (ladderFoam ρ) = ρ := by
  have h : (subst replacement).comp ladderFoam = AlgHom.id ℤ (Cell m) := by
    apply FreeAlgebra.hom_ext
    funext l
    simp [ladderFoam, replacement]
  exact DFunLike.congr_fun h ρ

/-- A surface at a place is replaced by its value. -/
theorem subst_replacement_foam (C : p.Surface) : subst replacement (p.foam C) = value p C := by
  rw [Place.foam, subst_ι, whisk_nil]
  rfl

/-- **Bar-Natan's relations hold for the values of surfaces when the parameter vanishes.** -/
theorem subst_replacement_relations {ρ : SurfaceCell m} (h : ρ ∈ p.relations) :
    subst replacement ρ ∈ zeroIdeal p.1.reg p.1.dom p.1.cod := by
  have h0 : ∀ C : p.Surface, Cob3Dotl.homMk ℤ C = 0 →
      value p C ∈ zeroIdeal p.1.reg p.1.dom p.1.cod := fun C hC => by
    simpa using value_sub_mem_zeroIdeal p (C := C) (a := 0) (b := 0) (by simpa using hC)
  rcases h with rfl | ⟨C, D, rfl⟩ | rfl | ⟨C, rfl⟩ | ⟨C, rfl⟩ | ⟨C, hC, rfl⟩ | ⟨D, rfl⟩
  · rw [map_sub, map_one, subst_replacement_foam]
    simpa using value_sub_mem_zeroIdeal p (C := .id _) (a := 1) (b := 0)
      (by simpa using Cob3Dotl.homMk_id ℤ _)
  · have h := value_sub_mem_zeroIdeal p (C := C.comp D) (a := (coords p C).1 * (coords p D).1)
      (b := (coords p C).1 * (coords p D).2 + (coords p C).2 * (coords p D).1) (by
        rw [← Cob3Dotl.homMk_comp, homMk_eq_coords p C, homMk_eq_coords p D]
        simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.zsmul_comp,
          Preadditive.comp_zsmul, Category.id_comp, Category.comp_id,
          homMk_comp_self (shape_cases p), smul_zero, add_zero]
        module)
    rw [map_sub, map_mul, subst_replacement_foam, subst_replacement_foam, subst_replacement_foam]
    convert sub_mem (Submodule.smul_mem _ ((coords p C).2 * (coords p D).2) (place_cases p).1) h
      using 1
    simp only [value, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  · rw [map_sub, subst_replacement_foam, subst_replacement_ladderFoam]
    simpa using value_sub_mem_zeroIdeal p (C := p.shape.2.2) (a := 0) (b := 1) (by simp)
  · rw [subst_replacement_foam]
    exact h0 _ ((dottedFunction_homMk ℤ).sphere C)
  · rw [map_sub, subst_replacement_foam, subst_replacement_foam]
    exact value_sub_mem_zeroIdeal p
      (((dottedFunction_homMk ℤ).dotted_sphere C).trans (homMk_eq_coords p C))
  · rw [subst_replacement_foam]
    exact h0 C ((dottedFunction_homMk ℤ).two_dots C hC)
  · have h := value_sub_mem_zeroIdeal p (C := (DottedCobordism.neck p.curve).comp D)
      (a := (coords p ((DottedCobordism.caps p.curve ![1, 0]).comp D)).1 +
        (coords p ((DottedCobordism.caps p.curve ![0, 1]).comp D)).1)
      (b := (coords p ((DottedCobordism.caps p.curve ![1, 0]).comp D)).2 +
        (coords p ((DottedCobordism.caps p.curve ![0, 1]).comp D)).2) (by
        refine ((dottedFunction_homMk ℤ).neck D).trans
          ((congrArg₂ (· + ·) (homMk_eq_coords p _) (homMk_eq_coords p _)).trans ?_)
        module)
    rw [map_sub, map_add, subst_replacement_foam, subst_replacement_foam, subst_replacement_foam]
    convert h using 2
    simp only [value]
    module

/-! ### Foams between ladders among foams with dotted surfaces -/

/-- The inclusion of foams between ladders keeps every elementary foam. -/
theorem ladderFoam_eq_subst :
    ladderFoam (m := m) = subst fun g => FreeAlgebra.ι ℤ ([], Sum.inl g, []) := by
  apply FreeAlgebra.hom_ext
  funext l
  simp [ladderFoam]

/-- An elementary foam goes between its words among foams with dotted surfaces. -/
theorem ι_inl_mem_cells (g : Gen m) : (FreeAlgebra.ι ℤ ([], Sum.inl g, []) : SurfaceCell m) ∈
    cells ℤ Rung.act (·.gen.reg) (·.gen.dom) (·.gen.cod) g.reg g.dom g.cod :=
  ι_mem_cells (isDiag_cons_iff.2 ⟨rfl, g.2.2.1, (List.append_nil _).symm,
    isDiag_nil_iff.2 (List.append_nil _)⟩)

/-- A dotted surface goes between the ladders of its place. -/
theorem foam_mem_cells (C : p.Surface) : p.foam C ∈
    cells ℤ Rung.act (·.gen.reg) (·.gen.dom) (·.gen.cod) p.1.reg p.1.dom p.1.cod :=
  ι_mem_cells (isDiag_cons_iff.2 ⟨rfl, congrArg (wordAct Rung.act · _) p.2,
    (List.append_nil _).symm, isDiag_nil_iff.2 (List.append_nil _)⟩)

/-- Bar-Natan's relations of surfaces at a place hold for foams with dotted surfaces. -/
theorem mem_surfaceIdeal {ρ : SurfaceCell m} (h : ρ ∈ p.relations)
    (hc : ρ ∈ cells ℤ Rung.act (·.gen.reg) (·.gen.dom) (·.gen.cod) p.1.reg p.1.dom p.1.cod) :
    ρ ∈ surfaceIdeal p.1.reg p.1.dom p.1.cod :=
  mem_ideal_of_mem (Or.inr ⟨p, rfl, rfl, rfl, h⟩) hc

/-- The elementary foam at a place is the surface `Place.shape`. -/
theorem foam_shape_sub_mem : p.foam p.shape.2.2 - ladderFoam (FreeAlgebra.ι ℤ ([], p.1, [])) ∈
    surfaceIdeal p.1.reg p.1.dom p.1.cod :=
  mem_surfaceIdeal p (Or.inr <| Or.inr <| Or.inl rfl) (sub_mem (foam_mem_cells p _) (by
    simpa [ladderFoam_eq_subst] using ι_inl_mem_cells p.1))

/-- The classes of the surfaces at a place respect the relations of dotted cobordisms. -/
theorem dottedFunction_foam : DottedFunction fun C : p.Surface =>
    (surfaceIdeal p.1.reg p.1.dom p.1.cod).mkQ (p.foam C) where
  sphere C := (Submodule.Quotient.mk_eq_zero _).2 (mem_surfaceIdeal p
    (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨C, rfl⟩) (foam_mem_cells p _))
  dotted_sphere C := (Submodule.Quotient.eq _).2 (mem_surfaceIdeal p
    (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨C, rfl⟩)
    (sub_mem (foam_mem_cells p _) (foam_mem_cells p _)))
  two_dots C h := (Submodule.Quotient.mk_eq_zero _).2 (mem_surfaceIdeal p
    (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨C, h, rfl⟩) (foam_mem_cells p _))
  neck D := (Submodule.Quotient.eq _).2 (mem_surfaceIdeal p
    (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨D, rfl⟩)
    (sub_mem (foam_mem_cells p _) (add_mem (foam_mem_cells p _) (foam_mem_cells p _))))

/-- The parameter vanishes with the dotted surfaces. -/
theorem ladderFoam_param_mem (x : Option (Labels m)) :
    ladderFoam (foamCell x [] .param []) ∈ surfaceIdeal x [] [] := by
  rcases x with _ | ℓ
  · simp [foamCell]
  · let p : Place m := ⟨⟨(ℓ, ⟨_, _, .param⟩), rfl, rfl, trivial⟩, rfl⟩
    have h₁ := (Submodule.Quotient.mk_eq_zero _).1 ((dottedFunction_foam p).two_dots p.shape.2.2
      (Or.inr ⟨(0, 3), Multiset.mem_cons_self (0, 3) 0, by decide⟩))
    have h := sub_mem h₁ (foam_shape_sub_mem p)
    rwa [sub_sub_cancel, ← foamCell_gen] at h

/-- **Foams between ladders vanish with the dotted surfaces labelled `1` exactly when they vanish
with the parameter.** -/
theorem ladderFoam_mem_surfaceIdeal_iff {x : Option (Labels m)} {u v : List (Rung m)}
    {ρ : Cell m} : ladderFoam ρ ∈ surfaceIdeal x u v ↔ ρ ∈ zeroIdeal x u v := by
  constructor <;> intro h
  · rw [← subst_replacement_ladderFoam ρ]
    refine subst_mem_ideal replacement_mem_foamCells ?_ h
    rintro x u v ρ (⟨σ, hσ, rfl⟩ | ⟨p, rfl, rfl, rfl, hρ⟩) hc
    · have hc' := subst_mem_cells replacement_mem_foamCells hc
      rw [subst_replacement_ladderFoam] at hc' ⊢
      exact mem_ideal_of_mem (Or.inl hσ) hc'
    · exact subst_replacement_relations p hρ
  · rw [ladderFoam_eq_subst]
    refine subst_mem_ideal ι_inl_mem_cells ?_ h
    rintro x u v ρ (hρ | ⟨rfl, rfl, rfl⟩) hc
    · exact mem_ideal_of_mem (Or.inl ⟨ρ, hρ, by rw [ladderFoam_eq_subst]⟩)
        (subst_mem_cells ι_inl_mem_cells hc)
    · rw [← ladderFoam_eq_subst]
      exact ladderFoam_param_mem x

/-- **Every dotted surface at a place is a combination of foams between ladders**, namely its
value. -/
theorem foam_sub_value_mem (C : p.Surface) :
    p.foam C - ladderFoam (value p C) ∈ surfaceIdeal p.1.reg p.1.dom p.1.cod := by
  obtain ⟨c, h, hc⟩ := exists_eq_zsmul (shape_cases p) (dottedFunction_foam p) C
  set q := (surfaceIdeal p.1.reg p.1.dom p.1.cod).mkQ
  have h₁ : q (p.foam (.id _)) = q 1 := (Submodule.Quotient.eq _).2 (mem_surfaceIdeal p (Or.inl rfl)
    (sub_mem (foam_mem_cells p _) (one_mem_cells_of_eq _ p.2)))
  have h₂ : q (ladderFoam (value p C)) = q (ladderFoam (c.1 • 1 + c.2 • _)) :=
    (Submodule.Quotient.eq _).2 (by
      rw [← map_sub]
      exact ladderFoam_mem_surfaceIdeal_iff.2 (value_sub_mem_zeroIdeal p h))
  have h₃ : q (p.foam p.shape.2.2) = q (ladderFoam _) :=
    (Submodule.Quotient.eq _).2 (foam_shape_sub_mem p)
  refine (Submodule.Quotient.eq _).1 ((hc.trans ?_).trans h₂.symm)
  simp only [map_add, map_zsmul, map_one, h₁, h₃]

/-- **An equality of foams between ladders satisfies Bar-Natan's relations exactly when it holds
wherever foams agree with vanishing parameter.** -/
theorem satisfiesBarNatan_iff {E : ∀ (x : Option (Labels m)) (u v : List (Rung m)),
      foamCells x u v → foamCells x u v → Prop} :
    SatisfiesBarNatan E ↔ ∀ x u v ρ σ, FoamZero.Equal x u v ρ σ → E x u v ρ σ :=
  forall₅_congr fun _ _ _ _ _ => imp_congr_left ladderFoam_mem_surfaceIdeal_iff

/-- **With vanishing parameter, foams between ladders satisfy Bar-Natan's relations.** -/
theorem satisfiesBarNatan_foamZero : SatisfiesBarNatan (FoamZero.Equal (m := m)) :=
  satisfiesBarNatan_iff.2 fun _ _ _ _ _ h => h

end FurtherTheory.BarNatan

end
