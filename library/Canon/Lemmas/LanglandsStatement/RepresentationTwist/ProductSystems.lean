/-
Products of torsors with connection.
-/
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.InducedRecognition
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.SystemTwist

/-!
# Products of torsors with connection

Let the homomorphisms `π₁`, `π₂` identify a group with the product of the groups `G` and `F`.  On a
curve `X` the products `P × E` of the torsors `P` of `G` with connection and a fixed torsor `E` of
`F` with connection are torsors of the group with connection.  They have horizontal maps to `P`, to
`E` and, along a homomorphism `G × F ⟶ G`, to the twist of `P` by `E`.

## Main definitions

* `LanglandsStatement.pairSystems π₁ π₂ E`: the products, as a functor.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.Scheme.diagonalNeighbourhood ClassicalLanglands
  LanglandsTheory.BunPicard SatakeTheory.MainEquivalence

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {H G F : Over B} [GrpObj H] [GrpObj G] [GrpObj F] (π₁ : H ⟶ G)
  (π₂ : H ⟶ F) [IsMonHom π₁] [IsMonHom π₂] [IsIso (lift π₁ π₂)] {Y Y' : Over B}
  (P : SchemeTorsor G Y) (E : SchemeTorsor F Y) {P' : SchemeTorsor G Y'} {E' : SchemeTorsor F Y'}

/-- The fibre product of a torsor of `G` and one of `F`, as a torsor of a group which `π₁` and `π₂`
identify with the product. -/
def pair : SchemeTorsor H Y :=
  have := isMonHom_lift π₁ π₂
  ofGroupIso (P.prod E) (lift π₁ π₂)

/-- The fibre product, read through the identification of the groups. -/
def pairProd : (pair π₁ π₂ P E).tot ⟶ (P.prod E).tot :=
  𝟙 _

theorem isInducing_pairProd : IsInducing (lift π₁ π₂) (pairProd π₁ π₂ P E) where
  proj := Category.id_comp _
  act := by
    refine (Category.comp_id _).trans (congrArg (· ≫ (P.prod E).act) ?_)
    exact congrArg (lift · _) (Category.comp_id _).symm

/-- Its projection to the first factor. -/
def pairFst : (pair π₁ π₂ P E).tot ⟶ P.tot :=
  pairProd π₁ π₂ P E ≫ P.prodFst E

/-- Its projection to the second factor. -/
def pairSnd : (pair π₁ π₂ P E).tot ⟶ E.tot :=
  pairProd π₁ π₂ P E ≫ P.prodSnd E

theorem isInducing_pairFst : IsInducing π₁ (pairFst π₁ π₂ P E) := by
  have h := (isInducing_pairProd π₁ π₂ P E).comp (isInducing_prodFst P E)
  rwa [lift_fst] at h

theorem isInducing_pairSnd : IsInducing π₂ (pairSnd π₁ π₂ P E) := by
  have h := (isInducing_pairProd π₁ π₂ P E).comp (isInducing_prodSnd P E)
  rwa [lift_snd] at h

variable {P E}

/-- The map of fibre products given by a pair of maps. -/
def pairMapOver {f : Y' ⟶ Y} (m : MapOver f P' P) (n : MapOver f E' E) :
    MapOver f (pair π₁ π₂ P' E') (pair π₁ π₂ P E) :=
  (isInducing_pairFst π₁ π₂ P E).mapOver (isInducing_pairSnd π₁ π₂ P E)
    (isInducing_pairFst π₁ π₂ P' E') (isInducing_pairSnd π₁ π₂ P' E') m n

theorem pairMapOver_fst {f : Y' ⟶ Y} (m : MapOver f P' P) (n : MapOver f E' E) :
    (pairMapOver π₁ π₂ m n).hom ≫ pairFst π₁ π₂ P E = pairFst π₁ π₂ P' E' ≫ m.hom :=
  (isInducing_pairFst π₁ π₂ P E).mapOver_fst _ _ _ _ _

theorem pairMapOver_snd {f : Y' ⟶ Y} (m : MapOver f P' P) (n : MapOver f E' E) :
    (pairMapOver π₁ π₂ m n).hom ≫ pairSnd π₁ π₂ P E = pairSnd π₁ π₂ P' E' ≫ n.hom :=
  (isInducing_pairFst π₁ π₂ P E).mapOver_snd _ _ _ _ _

variable {π₁ π₂} in
/-- Maps to a fibre product are determined by their projections. -/
theorem pair_hom_ext {T : Over B} {f g : T ⟶ (pair π₁ π₂ P E).tot}
    (h₁ : f ≫ pairFst π₁ π₂ P E = g ≫ pairFst π₁ π₂ P E)
    (h₂ : f ≫ pairSnd π₁ π₂ P E = g ≫ pairSnd π₁ π₂ P E) : f = g :=
  ((isInducing_pairFst π₁ π₂ P E).isPullback (isInducing_pairSnd π₁ π₂ P E)).hom_ext h₁ h₂

theorem pairMapOver_prod {f : Y' ⟶ Y} (m : MapOver f P' P) (n : MapOver f E' E) :
    (pairMapOver π₁ π₂ m n).hom ≫ pairProd π₁ π₂ P E =
      pairProd π₁ π₂ P' E' ≫ (prodMapOver m n).hom := by
  refine (P.isPullback_prodFst E).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, prodMapOver_hom_fst]
    exact (pairMapOver_fst π₁ π₂ m n).trans (Category.assoc _ _ _)
  · rw [Category.assoc, Category.assoc, prodMapOver_hom_snd]
    exact (pairMapOver_snd π₁ π₂ m n).trans (Category.assoc _ _ _)

end AlgebraicGeometry.SchemeTorsor

/-- Composites of horizontal maps are horizontal. -/
theorem AlgebraicGeometry.SchemeTorsor.IsInducing.IsHorizontal.comp {B : Scheme.{u}}
    {G₁ G₂ G₃ X S : Over B} [GrpObj G₁] [GrpObj G₂] [GrpObj G₃] [IsSeparated X.hom] {π : G₁ ⟶ G₂}
    {π' : G₂ ⟶ G₃} {π'' : G₁ ⟶ G₃} {P₁ : SchemeTorsor G₁ (X ⊗ S)} {P₂ : SchemeTorsor G₂ (X ⊗ S)}
    {P₃ : SchemeTorsor G₃ (X ⊗ S)} {C₁ : P₁.ConnectionAlongFst} {C₂ : P₂.ConnectionAlongFst}
    {C₃ : P₃.ConnectionAlongFst} {t : P₁.tot ⟶ P₂.tot} {t' : P₂.tot ⟶ P₃.tot} {h : IsInducing π t}
    {h' : IsInducing π' t'} (H : h.IsHorizontal C₁ C₂) (H' : h'.IsHorizontal C₂ C₃)
    (h'' : IsInducing π'' (t ≫ t')) : h''.IsHorizontal C₁ C₃ := by
  rw [IsHorizontal] at H H' ⊢
  rw [← h.pull_comp h' h'', ← h.pull_comp h' h'', ← Category.assoc, H, Category.assoc, H',
    Category.assoc]

namespace LanglandsStatement

attribute [local instance] isIso_lift_fst_snd

variable {k : CommRingCat.{u}} {X H G F : Over (Spec k)} [GrpObj H] [GrpObj G] [GrpObj F]
  [IsSeparated X.hom] (π₁ : H ⟶ G) (π₂ : H ⟶ F) [IsMonHom π₁] [IsMonHom π₂] [IsIso (lift π₁ π₂)]
  (E : TorsorWithConnection F X)

section Connection

variable {S S' : Over (Spec k)} {P : SchemeTorsor G (X ⊗ S)} {P' : SchemeTorsor G (X ⊗ S')}
  (c : P.ConnectionAlongFst) (c' : P'.ConnectionAlongFst)

/-- The connection on the fibre product with the inverse image of `E`. -/
def pairConnection : (pair π₁ π₂ P (E.torsor.pullback (fst X S))).ConnectionAlongFst :=
  .ofParts (isInducing_pairFst _ _ _ _) (isInducing_pairSnd _ _ _ _) c (E.connectionAlongFst S)

theorem pairConnection_iso : (pairConnection π₁ π₂ E c).iso =
    (isInducing_pairFst π₁ π₂ P _).pullIso (isInducing_pairSnd π₁ π₂ P _) c.iso
      (E.connectionAlongFst S).iso :=
  rfl

/-- The projection to the torsor is horizontal. -/
theorem isHorizontal_pairFst :
    (isInducing_pairFst π₁ π₂ P _).IsHorizontal (pairConnection π₁ π₂ E c) c := by
  rw [IsInducing.IsHorizontal, pairConnection_iso, IsInducing.pullIso_fst]

/-- The projection to the inverse image of `E` is horizontal. -/
theorem isHorizontal_pairSnd :
    (isInducing_pairSnd π₁ π₂ P _).IsHorizontal (pairConnection π₁ π₂ E c)
      (E.connectionAlongFst S) := by
  rw [IsInducing.IsHorizontal, pairConnection_iso, IsInducing.pullIso_snd]

/-- The identification of the fibre products is horizontal. -/
theorem isHorizontal_pairProd :
    (isInducing_pairProd π₁ π₂ P _).IsHorizontal (pairConnection π₁ π₂ E c)
      (prodConnection E c) := by
  rw [IsInducing.IsHorizontal, pairConnection_iso, prodConnection_iso]
  exact (isInducing_prodFst P _).pullIso_pull (isInducing_prodSnd P _) _
    (isInducing_pairFst π₁ π₂ P _) (isInducing_pairSnd π₁ π₂ P _) _ _

variable {c c'} in
/-- Maps of fibre products are horizontal if their parts are. -/
theorem commutes_pairMapOver {g : S' ⟶ S} {m : MapOver (X ◁ g) P' P}
    (h : m.Commutes (firstOver X ◁ g) (whisker_exchange (firstSnd X) g)
      (whisker_exchange (firstFst X) g) c'.iso c.iso) :
    (pairMapOver π₁ π₂ m (pullbackFstMap E.torsor g)).Commutes (firstOver X ◁ g)
      (whisker_exchange (firstSnd X) g) (whisker_exchange (firstFst X) g)
      (pairConnection π₁ π₂ E c').iso (pairConnection π₁ π₂ E c).iso :=
  (isInducing_pairFst π₁ π₂ _ _).commutes_pullIso (isInducing_pairSnd π₁ π₂ _ _)
    (isInducing_pairFst π₁ π₂ _ _) (isInducing_pairSnd π₁ π₂ _ _) (pairMapOver_fst π₁ π₂ _ _)
      (pairMapOver_snd π₁ π₂ _ _) h (E.commutes_pullbackFstMap g)

end Connection

variable [SmoothOfRelativeDimension 1 X.hom]

/-- The fibre product of a torsor with connection with the inverse image of `E`. -/
def pairSystem (A : LocalSystemPoint X G) : LocalSystemPoint X H :=
  ⟨⟨A.toBunPoint.algebra, pair π₁ π₂ A.toBunPoint.torsor _⟩, pairConnection π₁ π₂ E A.connection⟩

/-- The map of fibre products with the inverse images of `E`. -/
def pairSystemMap {A C : LocalSystemPoint X G} (m : A ⟶ C) :
    pairSystem π₁ π₂ E A ⟶ pairSystem π₁ π₂ E C :=
  ⟨⟨m.toBunHom.map, pairMapOver π₁ π₂ m.toBunHom.torsor (pullbackFstMap E.torsor _)⟩,
    commutes_pairMapOver π₁ π₂ E m.comm⟩

variable {A C : LocalSystemPoint X G} (m : A ⟶ C)

theorem pairSystemMap_fst :
    (pairSystemMap π₁ π₂ E m).toBunHom.torsor.hom ≫ pairFst π₁ π₂ _ _ =
      pairFst π₁ π₂ _ _ ≫ m.toBunHom.torsor.hom :=
  pairMapOver_fst π₁ π₂ _ _

theorem pairSystemMap_snd :
    (pairSystemMap π₁ π₂ E m).toBunHom.torsor.hom ≫ pairSnd π₁ π₂ _ _ =
      pairSnd π₁ π₂ _ _ ≫ (E.constantFamily.map m.toBunHom.map).toBunHom.torsor.hom :=
  pairMapOver_snd π₁ π₂ _ _

theorem pairSystemMap_prod :
    (pairSystemMap π₁ π₂ E m).toBunHom.torsor.hom ≫ pairProd π₁ π₂ _ _ =
      pairProd π₁ π₂ _ _ ≫ (prodMapOver m.toBunHom.torsor (pullbackFstMap E.torsor _)).hom :=
  pairMapOver_prod π₁ π₂ _ _

/-- **The product with a fixed torsor with connection** on a curve, as a functor. -/
def pairSystems : LocalSystemPoint X G ⥤ LocalSystemPoint X H where
  obj A := pairSystem π₁ π₂ E A
  map m := pairSystemMap π₁ π₂ E m
  map_id A := by
    refine LocalSystemPoint.Hom.ext (BunPoint.Hom.ext rfl (pair_hom_ext ?_ ?_))
    · refine (pairSystemMap_fst π₁ π₂ E (𝟙 A)).trans ?_
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · refine (pairSystemMap_snd π₁ π₂ E (𝟙 A)).trans ?_
      refine (congrArg (fun m => _ ≫ m.toBunHom.torsor.hom)
        (E.constantFamily.map_id A.toBunPoint.algebra)).trans ?_
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  map_comp {A C D} m n := by
    refine LocalSystemPoint.Hom.ext (BunPoint.Hom.ext rfl (pair_hom_ext ?_ ?_))
    · refine (pairSystemMap_fst π₁ π₂ E (m ≫ n)).trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pairSystemMap_fst π₁ π₂ E m)).trans ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (pairSystemMap_fst π₁ π₂ E n)).trans (Category.assoc _ _ _))
    · refine (pairSystemMap_snd π₁ π₂ E (m ≫ n)).trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pairSystemMap_snd π₁ π₂ E m)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (pairSystemMap_snd π₁ π₂ E n)).trans ((Category.assoc _ _ _).trans ?_))
      exact congrArg (fun m => _ ≫ m.toBunHom.torsor.hom)
        (E.constantFamily.map_comp m.toBunHom.map n.toBunHom.map).symm

section Twist

variable (ρ : G ⊗ F ⟶ G) [IsMonHom ρ] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]

/-- The map from the fibre product with the inverse image of `E` to the twist. -/
def pairTwist (A : LocalSystemPoint X G) : (pairSystem π₁ π₂ E A).toBunPoint.torsor.tot ⟶
    ((systemTwist ρ E).obj A).toBunPoint.torsor.tot :=
  pairProd π₁ π₂ _ _ ≫ toInducedAlong ρ _

theorem isInducing_pairTwist (A : LocalSystemPoint X G) :
    IsInducing (lift π₁ π₂ ≫ ρ) (pairTwist π₁ π₂ E ρ A) :=
  (isInducing_pairProd π₁ π₂ _ _).comp (isInducing_toInducedAlong ρ _)

/-- It is horizontal. -/
theorem isHorizontal_pairTwist (A : LocalSystemPoint X G) :
    (isInducing_pairTwist π₁ π₂ E ρ A).IsHorizontal (pairSystem π₁ π₂ E A).connection
      ((systemTwist ρ E).obj A).connection :=
  (isHorizontal_pairProd π₁ π₂ E A.connection).comp (isHorizontal_toInducedAlong _) _

/-- It is natural. -/
theorem pairSystemMap_twist : (pairSystemMap π₁ π₂ E m).toBunHom.torsor.hom ≫
    pairTwist π₁ π₂ E ρ A = pairTwist π₁ π₂ E ρ C ≫
      ((systemTwist ρ E).map m).toBunHom.torsor.hom := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toInducedAlong ρ _)
    (pairSystemMap_prod π₁ π₂ E m)).trans ((Category.assoc _ _ _).trans (Eq.trans ?_
      (Category.assoc _ _ _).symm)))
  exact congrArg (pairProd π₁ π₂ _ _ ≫ ·) (toInducedAlong_inducedMapOver _).symm

end Twist

end LanglandsStatement

end
