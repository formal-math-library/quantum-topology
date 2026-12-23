/-
The resolution of the circle by open boundaries, for cells and for moduli spaces at once.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Units
import Canon.Lemmas.ChainFactorization.CircleResolution.Proofs.Replacement
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Annulus.Exists
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.RoofResolutions

/-!
# The resolution of the circle over cells and moduli spaces

The twisted complex over the roof whose image among the cells resolves the circle resolves it in the
category of chains on moduli spaces, too.

## Main definitions

* `FurtherNotions.OpenClosedModuli.IsResolved`: a morphism of cells and one of surfaces that belong to
  one resolution over the roof.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_circleArrow`: **resolution of circles on moduli spaces.**
-/

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension ChainDGCategory
  DGSymmetricMonoidalCategory StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open CircleCap CircleCapping

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u} {b : L}
  {α : OpenClosedBoundary L}

namespace RoofOpening

variable (K d) in
/-- Open boundaries have nothing to open. -/
def ofOpen (b : L) (γ : OpenBoundary L) : RoofOpening K d b γ.1 where
  source := γ
  rims := ∅
  cells := 𝟙 (⟨γ.1⟩ : OpenClosed K d L)
  isAnnuli := isAnnuli_surfaceId b γ.2
  chain := 𝟙 (⟨γ.1⟩ : OpenClosedChains K d L)
  isAnnulusChain := isAnnulusChain_id K d γ
  target := γ
  targetRims := ∅
  capCells := 𝟙 (⟨γ.1⟩ : OpenClosed K d L)
  isCaps := by
    rw [γ.2]
    exact isCaps_surfaceId K d b γ.2
  capChain := 𝟙 (⟨γ.1⟩ : OpenClosedChains K d L)
  isCapChain := isCapChain_id K d γ
  scalar := 1
  scalar_ne_zero := one_ne_zero
  hom := 𝟙 (roofObj K d γ)
  d_hom := d_id _
  cells_comp := by
    have h : cellsOf (𝟙 (roofObj K d γ)) = 𝟙 (⟨γ.1⟩ : OpenClosed K d L) :=
      (roofCells K d L).map_id (roofObj K d γ)
    rw [h, Category.comp_id, AreHomologous, sub_self]
    exact zero_mem _
  chain_comp := by
    have h : chainsOf (𝟙 (roofObj K d γ)) = 𝟙 (⟨γ.1⟩ : OpenClosedChains K d L) :=
      (roofChains K d L).map_id (roofObj K d γ)
    rw [h, one_smul, Category.comp_id, AreHomologous, sub_self]
    exact zero_mem _

variable {α' : OpenClosedBoundary L} (O : RoofOpening K d b α) (O' : RoofOpening K d b α')

theorem cellsHom_mem : closedDegZero _ O.cellsHom := O.cells_mem

theorem chainHom_mem : closedDegZero _ O.chainHom := O.smul_chain_mem

theorem μ_map_comp_roofCells {β γ : OpenBoundary L} {X : OpenClosed K d L}
    (x : (roofCells K d L).obj (roofObj K d (β.union γ)) ⟶ X) :
    (roofCells K d L).μ (roofObj K d β) (roofObj K d γ) ≫
      (roofCells K d L).map (roofObjUnion K d β γ).hom ≫ x = x := by
  rw [← Category.assoc, μ_comp_map_roofCells]
  exact Category.id_comp x

theorem μ_map_comp_roofChains {β γ : OpenBoundary L} {X : OpenClosedChains K d L}
    (x : (roofChains K d L).obj (roofObj K d (β.union γ)) ⟶ X) :
    (roofChains K d L).μ (roofObj K d β) (roofObj K d γ) ≫
      (roofChains K d L).map (roofObjUnion K d β γ).hom ≫ x = x := by
  rw [← Category.assoc, μ_comp_map_roofChains]
  exact Category.id_comp x

theorem union_cellsHom :
    (roofCells K d L).μ (roofObj K d O.source) (roofObj K d O'.source) ≫
      (roofCells K d L).map (roofObjUnion K d O.source O'.source).hom ≫ (O.union O').cellsHom =
        tensorHom O.cellsHom O'.cellsHom :=
  μ_map_comp_roofCells (O.union O').cells

theorem smul_unionChains (r s : K) {β β' : OpenClosedBoundary L}
    (x : (⟨β⟩ : OpenClosedChains K d L) ⟶ ⟨α⟩) (x' : (⟨β'⟩ : OpenClosedChains K d L) ⟶ ⟨α'⟩) :
    (r * s) • unionChains x x' = unionChains (r • x) (s • x') :=
  (tensorHom_smul_smul r s x x').symm

theorem union_chainHom :
    (roofChains K d L).μ (roofObj K d O.source) (roofObj K d O'.source) ≫
      (roofChains K d L).map (roofObjUnion K d O.source O'.source).hom ≫ (O.union O').chainHom =
        tensorHom O.chainHom O'.chainHom :=
  (μ_map_comp_roofChains ((O.union O').scalar • (O.union O').chain)).trans
    (smul_unionChains O.scalar O'.scalar O.chain O'.chain)

end RoofOpening

/-- The union of two resolutions. -/
def RoofResolution.union {α' : OpenClosedBoundary L} {O : RoofOpening K d b α}
    {O' : RoofOpening K d b α'} (S : RoofResolution O) (S' : RoofResolution O') :
    RoofResolution (O.union O') :=
  CommonResolution.union S S' O.cellsHom_mem O.chainHom_mem
    (roofObjUnion_mem (K := K) (d := d) O.source O'.source)
    (O.union_cellsHom O') (O.union_chainHom O')

/-- The closed morphisms `A` of cells and `B` of surfaces belong to one resolution over the roof. -/
def IsResolved (b : L)
    (A : ClosedArrow K (TwistedComplexes.{u} K (OpenClosed K d L)))
    (B : ClosedArrow K (TwistedComplexes.{u} K (OpenClosedChains K d L))) : Prop :=
  ∃ (α : OpenClosedBoundary L) (O : RoofOpening K d b α) (S : RoofResolution O),
    (∃ r, Twisted.HasRank S.obj r) ∧ ClosedIso S.fstArrow A ∧ ClosedIso S.sndArrow B

variable {A A' : ClosedArrow K (TwistedComplexes.{u} K (OpenClosed K d L))}
  {B B' : ClosedArrow K (TwistedComplexes.{u} K (OpenClosedChains K d L))}

theorem IsResolved.union (h : IsResolved b A B)
    (h' : IsResolved b A' B') : IsResolved b (A.union A') (B.union B') := by
  obtain ⟨α, O, S, ⟨r, hr⟩, hA, hB⟩ := h
  obtain ⟨α', O', S', ⟨r', hr'⟩, hA', hB'⟩ := h'
  refine ⟨_, O.union O', S.union S', ⟨_, hr.tensor hr'⟩, ?_, ?_⟩
  · exact CommonResolution.closedIso_fstArrow_union S S' O.cellsHom_mem O.chainHom_mem
      (roofObjUnion_mem O.source O'.source) (O.union_cellsHom O') (O.union_chainHom O') hA hA'
  · exact CommonResolution.closedIso_sndArrow_union S S' O.cellsHom_mem O.chainHom_mem
      (roofObjUnion_mem O.source O'.source) (O.union_cellsHom O') (O.union_chainHom O') hB hB'

theorem isResolved_ofObj (b : L) (γ : OpenBoundary L) :
    IsResolved (K := K) (d := d) b
      (.ofObj K ((TwistedComplexes.inclusion K (OpenClosed K d L)).obj ⟨γ.1⟩))
      (.ofObj K ((TwistedComplexes.inclusion K (OpenClosedChains K d L)).obj ⟨γ.1⟩)) := by
  obtain ⟨S, hS, h, h'⟩ := CommonResolution.exists_self
    (TwistedComplexes.extension.{u} (roofCells K d L))
    (TwistedComplexes.extension.{u} (roofChains K d L)) (w := roofObj K d γ)
    (x := (RoofOpening.ofOpen K d b γ).cellsHom) (y := (RoofOpening.ofOpen K d b γ).chainHom)
    rfl (one_smul _ _)
  exact ⟨γ.1, .ofOpen K d b γ, S, hS ▸ ⟨fun _ => 0, TwistedComplexes.hasRank_inclusion _ _⟩, h, h'⟩

/-- The circle can be opened. -/
theorem nonempty_roofOpening (b : L) : Nonempty (RoofOpening K d b (circleBoundary L)) := by
  obtain ⟨x, hx⟩ := exists_isAnnulusChain_circle K d b
  obtain ⟨y, hy⟩ := exists_isCapChain (K := K) (d := d) (α := circleBoundary L)
    (β := ⟨capInterval b, rfl⟩) (Equiv.sumEmpty (Fin 1) (Fin 0)) (fun _ => rfl) fun k => k.elim0
  rw [show Set.range (fun k : Fin 1 => Equiv.sumEmpty (Fin 1) (Fin 0) (.inl k)) = Set.univ from
    Set.range_eq_univ.2 fun k => ⟨k, rfl⟩] at hy
  obtain ⟨c, e, hc, he, h₁, h₂⟩ := exists_roof_annulus b hx hy
  have h₃ : AreHomologous (R := K) (chainsOf e) ((c • x) ≫ y) :=
    (congrArg (AreHomologous (R := K) (chainsOf e)) (Linear.smul_comp _ _ _ c x y)).mpr h₂
  exact ⟨⟨_, _, _, isAnnuli_closeInterval b, _, hx, _, _, _, isCaps_capCell b, _, hy, c, hc, e, he,
    h₁, h₃⟩⟩

open CircleResolution

/-- Annuli from the complex of cyclic words to the circle, on the morphisms from a complex of open
boundaries. -/
theorem isHomologyIso_rightComp_annuli {W : TwistedComplexes.{u} K (OpenClosed K d L)}
    (hW : HasOpenSummands W) {r : W.obj.ι → ℕ} (hr : Twisted.HasRank W r) :
    IsHomologyIso (ChainDGCategory.d W (closedResolution K d L))
      (ChainDGCategory.d W ((TwistedComplexes.inclusion.{u} K (OpenClosed K d L)).obj
        ⟨circleBoundary L⟩)) (Linear.rightComp K W (annuli K d L)) := by
  let ρ := (StrictUnitalDGSymmetricMonoidalCategory.rightUnit K
    (OpenClosed K d L)).twistedComplexes
  exact ρ.isHomologyIso_rightComp closed_annuli
    (isHomologyIso_rightComp_union hW hr (TwistedComplexes.hasRank_inclusion _ fun _ => 0))

/-- The resolution of the circle by cyclic words, over the roof. -/
theorem exists_roofResolution (O : RoofOpening K d b (circleBoundary L))
    {X : TwistedComplexes.{u} K (Roof K d L)} (hX : ∃ r, Twisted.HasRank X r)
    (h : ClosedIso ((TwistedComplexes.map (roofCells K d L)).obj X) (closedResolution K d L)) :
    ∃ S : RoofResolution O, S.obj = X ∧
      ClosedIso S.fstArrow ⟨_, _, annuli K d L, closed_annuli⟩ := by
  have H := correspond_caps O.isCapChain O.isCaps
  refine CommonResolution.exists_of_correspond (F := roofCells K d L) (G := roofChains K d L)
    (w := roofObj K d O.source) (v := roofObj K d O.target) (x := O.cellsHom) (y := O.chainHom) H
    O.cells_mem O.smul_chain_mem (e := O.hom) O.d_hom O.cells_comp O.chain_comp
    (isQuasiFullyFaithful_roofCells K d L) hX h closed_annuli ?_
  exact isHomologyIso_rightComp_annuli (hasOpenSummands_inclusion ⟨⟨O.source.1⟩, O.source.2⟩)
    (TwistedComplexes.hasRank_inclusion _ fun _ => 0)

theorem IsResolved.power {A : ClosedArrow K (TwistedComplexes.{u} K (OpenClosed K d L))}
    {B : ClosedArrow K (TwistedComplexes.{u} K (OpenClosedChains K d L))} (h : IsResolved b A B)
    (γ : OpenBoundary L) : ∀ n, IsResolved b
      (DGSymmetricMonoidalCategory.power A n
        (.ofObj K ((TwistedComplexes.inclusion K (OpenClosed K d L)).obj ⟨γ.1⟩)))
      (DGSymmetricMonoidalCategory.power B n
        (.ofObj K ((TwistedComplexes.inclusion K (OpenClosedChains K d L)).obj ⟨γ.1⟩)))
  | 0 => isResolved_ofObj b γ
  | n + 1 => h.union (h.power γ n)

section Transfer

variable {A : ClosedArrow K (TwistedComplexes.{u} K (OpenClosed K d L))}
  {B : ClosedArrow K (TwistedComplexes.{u} K (OpenClosedChains K d L))} (h : IsResolved b A B)
  (hA : ∀ Z : OpenClosed K d L, IsHomologyIso
    (ChainDGCategory.d A.target ((TwistedComplexes.inclusion K _).obj Z))
    (ChainDGCategory.d A.source _) (Linear.leftComp K _ A.hom))

include h hA

/-- The morphisms from a resolution. -/
theorem IsResolved.isHomologyIso_leftComp (Z : OpenClosedChains K d L) : IsHomologyIso
    (ChainDGCategory.d B.target ((TwistedComplexes.inclusion K _).obj Z))
    (ChainDGCategory.d B.source _) (Linear.leftComp K _ B.hom) := by
  obtain ⟨α, O, S, hS, h₁, h₂⟩ := h
  exact S.isHomologyIso_leftComp_of_snd h₂ (RoofResolution.isHomologyIso_leftComp S hS
    (fun Z => S.isHomologyIso_leftComp_fst h₁ (hA Z)) Z)

/-- The morphisms to a resolution. -/
theorem IsResolved.isHomologyIso_rightComp {W : TwistedComplexes.{u} K (Roof K d L)}
    (hW : ∃ r, Twisted.HasRank W r)
    (hA' : IsHomologyIso
      (ChainDGCategory.d ((TwistedComplexes.map (roofCells K d L)).obj W) A.source)
      (ChainDGCategory.d _ A.target) (Linear.rightComp K _ A.hom)) :
    IsHomologyIso
      (ChainDGCategory.d ((TwistedComplexes.map (roofChains K d L)).obj W) B.source)
      (ChainDGCategory.d _ B.target) (Linear.rightComp K _ B.hom) := by
  obtain ⟨α, O, S, hS, h₁, h₂⟩ := h
  exact S.isHomologyIso_rightComp_of_snd h₂ (RoofResolution.isHomologyIso_rightComp S hS
    (fun Z => S.isHomologyIso_leftComp_fst h₁ (hA Z)) hW (S.isHomologyIso_rightComp_fst h₁ hA'))

end Transfer

/-- The images of twisted complexes over the roof have no circles. -/
theorem hasOpenSummands_map (W : TwistedComplexes.{u} K (Roof K d L)) :
    HasOpenSummands ((TwistedComplexes.map (roofCells K d L)).obj W) :=
  fun i => (W.obj.obj i).obj.fst.property

/-- **Resolution of circles on moduli spaces.** A twisted complex over the roof whose image among
the cells resolves the circle has a morphism to the circle in the category of chains on moduli
spaces.  The unions of its copies with open boundaries resolve the boundaries with circles. -/
theorem exists_circleArrow (b : L) {X : TwistedComplexes.{u} K (Roof K d L)}
    (hX : ∃ r, Twisted.HasRank X r)
    (h : ClosedIso ((TwistedComplexes.map (roofCells K d L)).obj X) (closedResolution K d L)) :
    ∃ (A : (TwistedComplexes.map (roofChains K d L)).obj X ⟶
        (TwistedComplexes.inclusion.{u} K (OpenClosedChains K d L)).obj ⟨circleBoundary L⟩)
      (hA : closedDegZero _ A),
      (∀ s Z, IsHomologyIso
        (ChainDGCategory.d (circleArrow (F := OpenClosedChains.mk) hA s).target
          ((TwistedComplexes.inclusion K _).obj Z))
        (ChainDGCategory.d (circleArrow (F := OpenClosedChains.mk) hA s).source _)
        (Linear.leftComp K _ (circleArrow (F := OpenClosedChains.mk) hA s).hom)) ∧
      ∀ W : TwistedComplexes.{u} K (Roof K d L), (∃ r, Twisted.HasRank W r) → ∀ s, IsHomologyIso
        (ChainDGCategory.d ((TwistedComplexes.map (roofChains K d L)).obj W)
          (circleArrow (F := OpenClosedChains.mk) hA s).source)
        (ChainDGCategory.d _ (circleArrow (F := OpenClosedChains.mk) hA s).target)
        (Linear.rightComp K _ (circleArrow (F := OpenClosedChains.mk) hA s).hom) := by
  obtain ⟨O⟩ := nonempty_roofOpening (K := K) (d := d) b
  obtain ⟨S, hS, hS'⟩ := exists_roofResolution O hX h
  obtain ⟨A, hA, e⟩ := CommonResolution.exists_snd S hS
  have h₀ : IsResolved b ⟨_, _, annuli K d L, closed_annuli⟩ ⟨_, _, A, hA⟩ :=
    ⟨_, O, S, hS ▸ hX, hS', e⟩
  have h₁ (s : OpenClosedBoundary L) : IsResolved b
      (circleArrow (F := OpenClosed.mk) (closed_annuli (K := K) (d := d)) s)
      (circleArrow (F := OpenClosedChains.mk) hA s) :=
    h₀.power ⟨withCircles s 0, rfl⟩ s.numClosed
  refine ⟨A, hA, fun s Z => (h₁ s).isHomologyIso_leftComp
    (isHomologyIso_leftComp_circleArrow b s) Z, fun W ⟨r, hr⟩ s => ?_⟩
  exact (h₁ s).isHomologyIso_rightComp (isHomologyIso_leftComp_circleArrow b s) ⟨r, hr⟩
    (isHomologyIso_rightComp_circleArrow (hasOpenSummands_map W) (hr.image _) s)

end FurtherNotions.OpenClosedModuli
