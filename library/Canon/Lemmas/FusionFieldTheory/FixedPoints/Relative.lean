/-
Equivariant maps from a free simplicial set, one obstruction at a time.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.SkeletonExtension
import Canon.Lemmas.HigherCat.FreeEquivariantLift

/-!
# Equivariant maps out of a free simplicial set through an auxiliary one

Let a simplicial group `G` act freely on `P`, and let `φ : Y' ⟶ Y` be equivariant. If `Y'` fills
the boundaries below dimension `d`, the boundaries of dimension `d` in `Y'` die in `Y`, and `Y`
fills those of larger dimension, then there is an equivariant map from `P` to `Y`: it comes from
`Y'` below dimension `d`, so the only obstruction, in dimension `d`, vanishes.

* `FusionFieldTheory.exists_lift_boundary_orbitMap`: the extension over one free orbit.
* `FusionFieldTheory.exists_equivariantHom_of_relative`: the equivariant map.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace FusionFieldTheory

variable {G P Y' Y : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G Y'] [ModObj G Y]

/-- The map of orbits of products given by an equivariant map, in one dimension. -/
def orbitMapApp (P : SSet.{u}) [ModObj G P] (φ : Y' ⟶ Y) [IsModHom G φ] (c : SimplexCategoryᵒᵖ) :
    (orbitProd G P Y').obj c → (orbitProd G P Y).obj c :=
  letI := tensorModObj G P Y'
  Quot.lift (fun x : (P ⊗ Y').obj c => orbitPair G P Y x.1 (φ.app c x.2))
    (fun x x' h => by
      obtain ⟨g, rfl⟩ := h
      obtain ⟨p, y⟩ := x
      change orbitPair G P Y p (φ.app c y) =
        orbitPair G P Y (smulApp G P g p) (φ.app c (smulApp G Y' g y))
      rw [(isModHom_iff_smulApp G Y' Y φ).1 inferInstance c g y, orbitPair_smul])

/-- The map of orbits of products given by an equivariant map of the second factors. -/
def orbitMap (P : SSet.{u}) [ModObj G P] (φ : Y' ⟶ Y) [IsModHom G φ] :
    orbitProd G P Y' ⟶ orbitProd G P Y where
  app c := ↾(orbitMapApp P φ c)
  naturality c d θ := by
    let _ := tensorModObj G P Y'
    ext x
    induction x using Quot.ind with
    | _ x =>
      exact congrArg (orbitPair G P Y (P.map θ x.1))
        (NatTrans.naturality_apply φ θ x.2)

/-- The map of orbits takes the orbit of a pair to the orbit of its image. -/
theorem orbitMap_app_orbitPair (φ : Y' ⟶ Y) [IsModHom G φ] {c : SimplexCategoryᵒᵖ} (p : P.obj c)
    (y : Y'.obj c) :
    (orbitMap P φ).app c (orbitPair G P Y' p y) = orbitPair G P Y p (φ.app c y) :=
  rfl

/-- The map of orbits lies over the orbits of the first factor. -/
theorem orbitMap_orbitFst (φ : Y' ⟶ Y) [IsModHom G φ] :
    orbitMap P φ ≫ orbitFst G P Y = orbitFst G P Y' := by
  ext c x
  induction x using Quot.ind with
  | _ x =>
    let _ := tensorModObj G P Y
    exact congrArg ((orbitFst G P Y).app c) (orbitMap_app_orbitPair φ x.1 x.2)

variable (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
      Function.Injective fun g : G.obj c => smulApp G P g p)
include hfree

/-- A section given on the boundary of a simplex of orbits through `Y'` extends over the simplex
in `Y`, when the boundaries of that dimension in `Y'` have fillers in `Y`. -/
theorem exists_lift_boundary_orbitMap (φ : Y' ⟶ Y) [IsModHom G φ] {n : ℕ}
    (hY : ∀ F : (∂Δ[n] : SSet.{u}) ⟶ Y', ∃ g : Δ[n] ⟶ Y, ∂Δ[n].ι ≫ g = F ≫ φ)
    (f : (∂Δ[n] : SSet.{u}) ⟶ orbitProd G P Y') (b : Δ[n] ⟶ orbitSSet G P)
    (hw : f ≫ orbitFst G P Y' = ∂Δ[n].ι ≫ b) :
    ∃ l : Δ[n] ⟶ orbitProd G P Y,
      ∂Δ[n].ι ≫ l = f ≫ orbitMap P φ ∧ l ≫ orbitFst G P Y = b := by
  obtain ⟨p, hp⟩ := Quot.exists_rep (SSet.yonedaEquiv b)
  let face : ∀ c, (Δ[n] : SSet.{u}).obj c → P.obj c := fun c s =>
    P.map (SSet.stdSimplex.objEquiv s).op p
  have hb : ∀ c s, b.app c s = Quot.mk (orbitRel G P c) (face c s) := fun c s => by
    conv_lhs => rw [← Equiv.symm_apply_apply SSet.yonedaEquiv b, ← hp]
    rfl
  have hex : ∀ c (s : (∂Δ[n] : SSet.{u}).obj c), ∃! y : Y'.obj c,
      f.app c s = orbitPair G P Y' (face c s.1) y := fun c s =>
    existsUnique_orbitPair hfree _ _ ((congrArg (fun ψ => ψ.app c s) hw).trans (hb c s.1))
  choose y hy huniq using hex
  let F : (∂Δ[n] : SSet.{u}) ⟶ Y' :=
    { app := fun c => ↾fun s => y c s
      naturality := fun c d θ => by
        ext s
        refine (huniq d _ _ ?_).symm
        refine ((NatTrans.naturality_apply f θ s).trans
          ((congrArg ((orbitProd G P Y').map θ) (hy c s)).trans
            (map_orbitPair G P Y' θ _ _))).trans ?_
        exact congrArg (fun z => orbitPair G P Y' z _) (Functor.map_comp_apply P _ θ p).symm }
  obtain ⟨g, hg⟩ := hY F
  refine ⟨SSet.yonedaEquiv.symm (orbitPair G P Y p (SSet.yonedaEquiv g)), ?_, ?_⟩
  · ext c s
    refine (map_orbitPair G P Y _ p (SSet.yonedaEquiv g)).trans ?_
    refine Eq.trans (congrArg (orbitPair G P Y _) ?_)
      ((congrArg ((orbitMap P φ).app c) (hy c s)).trans (orbitMap_app_orbitPair φ _ _)).symm
    refine Eq.trans ?_ (congrArg (fun ψ => ψ.app c s) hg)
    conv_rhs => rw [← Equiv.symm_apply_apply SSet.yonedaEquiv g]
    rfl
  · ext c s
    exact (hb c s).symm

/-- The projection from the orbits of a product lifts against the boundary inclusion of one
dimension when the second factor fills the boundaries of that dimension. -/
theorem hasLiftingProperty_boundary_of_fillers {n : ℕ}
    (hY : ∀ F : (∂Δ[n] : SSet.{u}) ⟶ Y, ∃ g : Δ[n] ⟶ Y, ∂Δ[n].ι ≫ g = F) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (orbitFst G P Y) := by
  refine ⟨fun {f b} sq => ?_⟩
  have : IsModHom G (𝟙 Y) := (isModHom_iff_smulApp G Y Y (𝟙 Y)).2 fun _ _ _ => rfl
  obtain ⟨l, h₁, h₂⟩ := exists_lift_boundary_orbitMap hfree (𝟙 Y) hY f b sq.w
  refine CommSq.HasLift.mk' { l := l, fac_left := h₁.trans ?_, fac_right := h₂ }
  ext c x
  change (orbitMap P (𝟙 Y)).app c (f.app c x) = f.app c x
  induction f.app c x using Quot.ind with
  | _ z => exact orbitMap_app_orbitPair (𝟙 Y) z.1 z.2

/-- When `Y'` fills the boundaries below dimension `d`, there is a section over the orbits of
the simplices below that dimension. -/
theorem exists_section_skeleton (d : ℕ)
    (hlow : ∀ n, n < d → ∀ F : (∂Δ[n] : SSet.{u}) ⟶ Y',
      ∃ g : Δ[n] ⟶ Y', ∂Δ[n].ι ≫ g = F) :
    ∃ s : ((orbitSSet G P).skeleton d : SSet.{u}) ⟶ orbitProd G P Y',
      s ≫ orbitFst G P Y' = ((orbitSSet G P).skeleton d).ι := by
  induction d with
  | zero =>
    have e : ∀ c (x : ((orbitSSet G P).skeleton 0 : SSet.{u}).obj c), False := fun c x => by
      have hx := x.2
      simp only [SSet.skeleton_zero] at hx
      exact hx.elim
    refine ⟨{ app := fun c => ↾fun x => (e c x).elim
              naturality := fun c c' θ => ?_ }, ?_⟩
    · ext x
      exact (e c x).elim
    · ext c x
      exact (e c x).elim
  | succ d ih =>
    obtain ⟨s, hs⟩ := ih fun n hn => hlow n (Nat.lt_succ_of_lt hn)
    obtain ⟨t, -, ht⟩ := exists_skeleton_succ_extension (orbitFst G P Y') (𝟙 _) d s
      (by rw [hs, Category.comp_id]) fun σ f hf => by
        have := hasLiftingProperty_boundary_of_fillers (P := P) hfree (hlow d d.lt_succ_self)
        have sq : CommSq (f ≫ s) ∂Δ[d].ι (orbitFst G P Y') (SSet.yonedaEquiv.symm σ.1) :=
          ⟨by rw [Category.assoc, hs, hf]⟩
        exact ⟨sq.lift, sq.fac_left, sq.fac_right.trans (Category.comp_id _).symm⟩
    exact ⟨t, ht.trans (Category.comp_id _)⟩

/-- **An equivariant map with one obstruction**: if `Y'` fills the boundaries below dimension
`d`, its boundaries of dimension `d` die in `Y`, and `Y` fills those of larger dimension, some
equivariant map goes from the free `P` to `Y`, with values in the image of `Y'` below dimension
`d`. -/
theorem exists_equivariantHom_of_relative (φ : Y' ⟶ Y) [IsModHom G φ] (d : ℕ)
    (hlow : ∀ n, n < d → ∀ F : (∂Δ[n] : SSet.{u}) ⟶ Y',
      ∃ g : Δ[n] ⟶ Y', ∂Δ[n].ι ≫ g = F)
    (hmid : ∀ F : (∂Δ[d] : SSet.{u}) ⟶ Y', ∃ g : Δ[d] ⟶ Y, ∂Δ[d].ι ≫ g = F ≫ φ)
    (hhigh : ∀ n, d < n → ∀ F : (∂Δ[n] : SSet.{u}) ⟶ Y,
      ∃ g : Δ[n] ⟶ Y, ∂Δ[n].ι ≫ g = F) :
    ∃ a : (equivariantHom G P Y).toSSet _⦋0⦌, ∀ m, m < d → ∀ p : P _⦋m⦌,
      ∃ y : Y' _⦋m⦌, a.1.app _ (⦋m⦌.const ⦋0⦌ 0).op p = φ.app _ y := by
  obtain ⟨s, hs⟩ := exists_section_skeleton (P := P) hfree d hlow
  obtain ⟨t, hts, ht⟩ := exists_skeleton_succ_extension (orbitFst G P Y) (𝟙 _) d
    (s ≫ orbitMap P φ) (by rw [Category.assoc, orbitMap_orbitFst, hs, Category.comp_id])
    fun σ f hf => by
      obtain ⟨l, h₁, h₂⟩ := exists_lift_boundary_orbitMap hfree φ hmid (f ≫ s)
        (SSet.yonedaEquiv.symm σ.1) (by rw [Category.assoc, hs, hf])
      exact ⟨l, h₁.trans (Category.assoc _ _ _), h₂.trans (Category.comp_id _).symm⟩
  have := hasLiftingProperty_skeleton_ι (Q := orbitSSet G P) (orbitFst G P Y) (d + 1)
    fun n hn => hasLiftingProperty_boundary_of_fillers hfree (hhigh n hn)
  have sq : CommSq t ((orbitSSet G P).skeleton (d + 1)).ι (orbitFst G P Y) (𝟙 _) :=
    ⟨ht⟩
  obtain ⟨a, ha⟩ := exists_equivariantHom_of_section (m := 0) hfree (snd _ _ ≫ sq.lift)
    (by rw [Category.assoc, sq.fac_right, Category.comp_id])
  refine ⟨a, fun m hm p => ?_⟩
  let q := Quot.mk (orbitRel G P (op ⦋m⦌)) p
  have hq : q ∈ ((orbitSSet G P).skeleton d).obj (op ⦋m⦌) :=
    (orbitSSet G P).mem_skeleton (i := m) _ hm
  obtain ⟨y, hy, -⟩ := existsUnique_orbitPair hfree p (s.app _ ⟨q, hq⟩)
    (congrArg (fun ψ => ψ.app _ ⟨q, hq⟩) hs)
  refine ⟨y, ?_⟩
  obtain ⟨z, -, huniq⟩ := existsUnique_orbitPair hfree p
    (orbitPair G P Y p (φ.app _ y)) rfl
  refine (huniq _ ?_).trans (huniq _ rfl).symm
  refine Eq.trans ?_ (ha (op ⦋m⦌) (⦋m⦌.const ⦋0⦌ 0).op p)
  have h₁ : t.app _ ⟨q, (orbitSSet G P).skeleton.monotone d.le_succ _ hq⟩ =
      (orbitMap P φ).app _ (s.app _ ⟨q, hq⟩) := congrArg (fun ψ => ψ.app _ ⟨q, hq⟩) hts
  have h₂ : sq.lift.app _ q = t.app _ ⟨q, (orbitSSet G P).skeleton.monotone d.le_succ _ hq⟩ :=
    congrArg (fun ψ => ψ.app _ ⟨q, (orbitSSet G P).skeleton.monotone d.le_succ _ hq⟩) sq.fac_left
  exact ((congrArg ((orbitMap P φ).app _) hy).trans (orbitMap_app_orbitPair φ p y)).symm.trans
    (h₁.symm.trans h₂.symm)

end FusionFieldTheory
