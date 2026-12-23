import Canon.ClassicalLanglands.ConnectionFamily

/-!
# Local systems are cofibred in groupoids over algebras

A torsor with connection on `X_R` has an inverse image along every map of algebras `R ⟶ S`, and a
morphism of such points factors uniquely over every factorisation of its map of algebras.

## Main results

* `ClassicalLanglands.LocalSystemPoint.exists_lift`
* `ClassicalLanglands.LocalSystemPoint.existsUnique_factor`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  AlgebraicGeometry.Scheme.diagonalNeighbourhood

namespace AlgebraicGeometry.SchemeTorsor.MapOver

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' N N' : Over B} {P : SchemeTorsor G Y}
  {Q : SchemeTorsor G Y'} {f : Y' ⟶ Y}

/-- An identification of inverse images of a torsor has exactly one compatible one on a torsor
mapping to it. -/
theorem exists_commutes (m : MapOver f Q P) {p₂' p₁' : N' ⟶ Y'} {p₂ p₁ : N ⟶ Y} (g : N' ⟶ N)
    (w₂ : g ≫ p₂ = p₂' ≫ f) (w₁ : g ≫ p₁ = p₁' ≫ f) (e : P.pullback p₂ ≅ P.pullback p₁) :
    ∃ e' : Q.pullback p₂' ≅ Q.pullback p₁', m.Commutes g w₂ w₁ e' e :=
  ⟨((m.pulledBack p₁' p₁ g w₁).lift
      ((m.pulledBack p₂' p₂ g w₂).compOver (ofIso e) (Category.comp_id g)) (𝟙 N')
      (Category.id_comp g)).toIso rfl,
    lift_hom_fst _ _ _ (Category.id_comp g)⟩

/-- Compatible identifications are the identity on a section when the given one is. -/
theorem Commutes.isIdOnSection {m : MapOver f Q P} {p₂' p₁' : N' ⟶ Y'} {p₂ p₁ : N ⟶ Y}
    {g : N' ⟶ N} {w₂ : g ≫ p₂ = p₂' ≫ f} {w₁ : g ≫ p₁ = p₁' ≫ f}
    {e' : Q.pullback p₂' ≅ Q.pullback p₁'} {e : P.pullback p₂ ≅ P.pullback p₁}
    (hm : m.Commutes g w₂ w₁ e' e) {d : Y ⟶ N} {d' : Y' ⟶ N'} (hd : d' ≫ g = f ≫ d)
    (h₂ : d ≫ p₂ = 𝟙 Y) (h₁ : d ≫ p₁ = 𝟙 Y) (h₂' : d' ≫ p₂' = 𝟙 Y') (h₁' : d' ≫ p₁' = 𝟙 Y')
    (he : P.IsIdOnSection d p₂ p₁ h₂ h₁ e) : Q.IsIdOnSection d' p₂' p₁' h₂' h₁' e' := by
  have key : ∀ {p' : N' ⟶ Y'} {p : N ⟶ Y} (w : g ≫ p = p' ≫ f) (h : d ≫ p = 𝟙 Y)
      (h' : d' ≫ p' = 𝟙 Y'), Q.sectionLift d' p' h' ≫ (m.pulledBack p' p g w).hom =
        m.hom ≫ P.sectionLift d p h := fun {p' p} w h h' => by
    refine (P.isPullback_pullbackFst p).hom_ext ?_ ?_
    · rw [Category.assoc, MapOver.pulledBack_fst, sectionLift_fst_assoc, Category.assoc,
        sectionLift_fst, Category.comp_id]
    · rw [Category.assoc, MapOver.pulledBack_proj, sectionLift_proj_assoc, Category.assoc,
        sectionLift_proj, hd, reassoc_of% m.isPullback.w]
  refine (m.pulledBack p₁' p₁ g w₁).isPullback.hom_ext ?_ ?_
  · calc (Q.sectionLift d' p₂' h₂' ≫ e'.hom.hom) ≫ (m.pulledBack p₁' p₁ g w₁).hom
        = Q.sectionLift d' p₂' h₂' ≫ (m.pulledBack p₂' p₂ g w₂).hom ≫ e.hom.hom := by
          rw [Category.assoc]
          exact congrArg (_ ≫ ·) hm
      _ = m.hom ≫ P.sectionLift d p₂ h₂ ≫ e.hom.hom := by
          rw [← Category.assoc, key, Category.assoc]
      _ = m.hom ≫ P.sectionLift d p₁ h₁ := congrArg (_ ≫ ·) he
      _ = Q.sectionLift d' p₁' h₁' ≫ (m.pulledBack p₁' p₁ g w₁).hom := (key w₁ h₁ h₁').symm
  · rw [Category.assoc, SchemeTorsor.Hom.hom_proj, sectionLift_proj, sectionLift_proj]

/-- A factor of a map compatible with identifications, through a compatible one, is compatible. -/
theorem Commutes.of_comp {Y'' N'' : Over B} {R : SchemeTorsor G Y''} {f' : Y'' ⟶ Y'}
    {f'' : Y'' ⟶ Y} {m' : MapOver f' R Q} {m : MapOver f Q P} {n : MapOver f'' R P}
    {p₂'' p₁'' : N'' ⟶ Y''} {p₂' p₁' : N' ⟶ Y'} {p₂ p₁ : N ⟶ Y} {g' : N'' ⟶ N'} {g : N' ⟶ N}
    {g'' : N'' ⟶ N} {w₂' : g' ≫ p₂' = p₂'' ≫ f'} {w₁' : g' ≫ p₁' = p₁'' ≫ f'}
    {w₂ : g ≫ p₂ = p₂' ≫ f} {w₁ : g ≫ p₁ = p₁' ≫ f} {w₂'' : g'' ≫ p₂ = p₂'' ≫ f''}
    {w₁'' : g'' ≫ p₁ = p₁'' ≫ f''} {e'' : R.pullback p₂'' ≅ R.pullback p₁''}
    {e' : Q.pullback p₂' ≅ Q.pullback p₁'} {e : P.pullback p₂ ≅ P.pullback p₁}
    (he : f' ≫ f = f'') (hn : n.hom = m'.hom ≫ m.hom) (hg : g'' = g' ≫ g)
    (hm : m.Commutes g w₂ w₁ e' e) (hc : n.Commutes g'' w₂'' w₁'' e'' e) :
    m'.Commutes g' w₂' w₁' e'' e' := by
  have hc' : e''.hom.hom ≫ (n.pulledBack p₁'' p₁ g'' w₁'').hom =
      (n.pulledBack p₂'' p₂ g'' w₂'').hom ≫ e.hom.hom := hc
  have hm' : e'.hom.hom ≫ (m.pulledBack p₁' p₁ g w₁).hom =
      (m.pulledBack p₂' p₂ g w₂).hom ≫ e.hom.hom := hm
  have c₁ : (n.pulledBack p₁'' p₁ g'' w₁'').hom =
      (m'.pulledBack p₁'' p₁' g' w₁').hom ≫ (m.pulledBack p₁' p₁ g w₁).hom :=
    (pulledBack_hom_congr (m' := m'.compOver m he) hn rfl w₁'' w₁'').trans
      (pulledBack_compOver m' m he _ _ _ _ _ hg w₁' w₁ w₁'')
  have c₂ : (n.pulledBack p₂'' p₂ g'' w₂'').hom =
      (m'.pulledBack p₂'' p₂' g' w₂').hom ≫ (m.pulledBack p₂' p₂ g w₂).hom :=
    (pulledBack_hom_congr (m' := m'.compOver m he) hn rfl w₂'' w₂'').trans
      (pulledBack_compOver m' m he _ _ _ _ _ hg w₂' w₂ w₂'')
  refine (m.pulledBack p₁' p₁ g w₁).isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, ← c₁, hc', c₂, Category.assoc, Category.assoc, hm']
  · simp only [Category.assoc, pulledBack_proj, SchemeTorsor.Hom.hom_proj,
      SchemeTorsor.Hom.hom_proj_assoc]

end AlgebraicGeometry.SchemeTorsor.MapOver

/-- The map of torsors of a composite. -/
theorem ClassicalLanglands.BunPoint.torsor_hom_comp {k : CommRingCat.{u}} {X G : Over (Spec k)}
    [GrpObj G] {A C E : BunPoint X G} (m : A ⟶ C) (n : C ⟶ E) :
    (m ≫ n).torsor.hom = n.torsor.hom ≫ m.torsor.hom :=
  rfl

namespace ClassicalLanglands.LocalSystemPoint

variable {k : CommRingCat.{u}} {X G : Over (Spec k)} [GrpObj G] [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]

/-- **Local systems have inverse images along maps of algebras.** -/
theorem exists_lift (A : LocalSystemPoint X G) {S : CommAlgCat.{u} k}
    (f : A.toBunPoint.algebra ⟶ S) :
    ∃ (C : LocalSystemPoint X G) (m : A ⟶ C), (toAlgebra X G).IsHomLift f m := by
  let s : (algSpec k).obj (op S) ⟶ (algSpec k).obj (op A.toBunPoint.algebra) :=
    (algSpec k).map f.op
  let P : SchemeTorsor G (X ⊗ (algSpec k).obj (op S)) := A.toBunPoint.torsor.pullback (X ◁ s)
  let t : SchemeTorsor.MapOver (X ◁ s) P A.toBunPoint.torsor := .ofPullback _ _
  obtain ⟨e, he⟩ := t.exists_commutes (firstOver X ◁ s) (whisker_exchange (firstSnd X) _)
    (whisker_exchange (firstFst X) _) A.connection.iso
  let C : LocalSystemPoint X G :=
    { toBunPoint := ⟨S, P⟩
      connection := ⟨e, he.isIdOnSection (whisker_exchange (firstDiag X) s).symm _ _ _ _
        A.connection.iso_diag⟩ }
  let m : A ⟶ C := ⟨{ map := f, torsor := t }, he⟩
  exact ⟨C, m, IsHomLift.map (toAlgebra X G) m⟩

/-- **Morphisms of local systems are cocartesian over algebras.** -/
theorem existsUnique_factor {A C : LocalSystemPoint X G} (m : A ⟶ C) ⦃D : LocalSystemPoint X G⦄
    (n : A ⟶ D) (g : (toAlgebra X G).obj C ⟶ (toAlgebra X G).obj D)
    (h : (toAlgebra X G).map m ≫ g = (toAlgebra X G).map n) :
    ∃! χ : C ⟶ D, (toAlgebra X G).map χ = g ∧ m ≫ χ = n := by
  change C.toBunPoint.algebra ⟶ D.toBunPoint.algebra at g
  replace h : m.toBunHom.map ≫ g = n.toBunHom.map := h
  have hw : ∀ Y : Over (Spec k),
      (Y ◁ (algSpec k).map g.op) ≫ Y ◁ (algSpec k).map m.toBunHom.map.op =
        Y ◁ (algSpec k).map n.toBunHom.map.op := fun Y => by
    rw [← MonoidalCategory.whiskerLeft_comp, ← Functor.map_comp, ← op_comp, h]
  let χ₀ : C.toBunPoint ⟶ D.toBunPoint :=
    { map := g, torsor := m.toBunHom.torsor.lift n.toBunHom.torsor _ (hw X) }
  have hχ₀ : χ₀.torsor.hom ≫ m.toBunHom.torsor.hom = n.toBunHom.torsor.hom :=
    SchemeTorsor.MapOver.lift_hom_fst _ _ _ (hw X)
  let χ : C ⟶ D :=
    ⟨χ₀, SchemeTorsor.MapOver.Commutes.of_comp (hw X) hχ₀.symm (hw (firstOver X)).symm m.comm
      n.comm⟩
  refine ⟨χ, ⟨rfl, Hom.ext (BunPoint.Hom.ext h hχ₀)⟩, ?_⟩
  rintro χ' ⟨hχ', hc⟩
  replace hχ' : χ'.toBunHom.map = g := hχ'
  have hc' : χ'.toBunHom.torsor.hom ≫ m.toBunHom.torsor.hom = n.toBunHom.torsor.hom :=
    congrArg (fun z => z.toBunHom.torsor.hom) hc
  refine Hom.ext (BunPoint.Hom.ext hχ' (m.toBunHom.torsor.isPullback.hom_ext
    (hc'.trans hχ₀.symm) ?_))
  rw [χ'.toBunHom.torsor.isPullback.w, χ₀.torsor.isPullback.w, hχ']

end ClassicalLanglands.LocalSystemPoint
