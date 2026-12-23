import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.InitialOverEdge
import Canon.Lemmas.InfinityCat.RelativeConesFibration
import Canon.Lemmas.InfinityCat.SectionColimitFull

/-!
# Colimits of sections over the base of a coCartesian fibration

Let `π : X ⟶ B` be an inner fibration and `ρ : B ⟶ S` a map such that `π ≫ ρ` is a coCartesian
fibration, as for a module `π` over an algebra `B` over finite sets `S`.  A cone over `B` is read
as a cone over `S`.  Let `G` be a class of colimit cocones in the fibres over `S`, closed under
transport, such that every diagram over `B` carries a cone that is initial over it and belongs to
`G`.  Then the sections of `π` that send given edges to edges coCartesian over `S` have colimits,
computed vertex by vertex in the fibres over `S` (Lurie, *Higher algebra*, Propositions 3.2.3.1
and 4.2.3.4, and *Higher topos theory*, Proposition 4.3.1.5).

## Main definitions and results

* `InfinityCat.relativeCones.compBase`: cones over `B` as cones over `S`.
* `InfinityCat.relativeCones.mem_of_isInitialOver`: `G` contains all initial cones.
* `InfinityCat.exists_isColimitCocone_sections_comp`: the colimits.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X B S K L : SSet.{u}} {π : X ⟶ B} {ρ : B ⟶ S} {u : K ⟶ B}

namespace relativeCones

/-- Cones over `B` as cones over a further base. -/
noncomputable def compBase (π : X ⟶ B) (ρ : B ⟶ S) (L : SSet.{u}) :
    relativeCones π L ⟶ relativeCones (π ≫ ρ) L :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
    have h₁ := condition₁ (p := π) (L := L) (𝟙 _)
    have h₂ := condition₂ (p := π) (L := L) (𝟙 _) =≫ (ihom (L ⊗ Δ[1])).map ρ
    simp only [apex, Category.id_comp, Category.assoc, ← MonoidalClosed.curry_natural_right,
      ← Functor.map_comp] at h₁ h₂
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, h₁, Category.assoc, lift_fst]
    · have e : MonoidalClosed.curry (snd (L ⊗ Δ[1]) B ≫ ρ) =
          ρ ≫ MonoidalClosed.curry (snd (L ⊗ Δ[1]) S) := by
        rw [← MonoidalClosed.curry_natural_left, whiskerLeft_snd]
      rw [Category.assoc, lift_snd, h₂, Category.assoc, lift_snd, Category.assoc, e])

variable {T : SSet.{u}}

/-- The cone is not changed. -/
theorem cone_comp_compBase (c : T ⟶ relativeCones π L) :
    cone (c ≫ compBase π ρ L) = cone c := by
  rw [cone, cone, Category.assoc c, compBase, pullback.lift_fst]

/-- The apex is not changed. -/
theorem apex_comp_compBase (c : T ⟶ relativeCones π L) :
    apex (c ≫ compBase π ρ L) = apex c := by
  rw [apex, apex, Category.assoc, compBase, pullback.lift_snd]

/-- The cone of a vertex is not changed. -/
theorem coneAt_compBase (z : (relativeCones π L) _⦋0⦌) :
    coneAt ((compBase π ρ L).app _ z) = coneAt z := by
  rw [coneAt_app, coneAt, ← Category.id_comp (compBase π ρ L), cone_comp_compBase]

/-- The apex of a vertex is not changed. -/
theorem apexAt_compBase (z : (relativeCones π L) _⦋0⦌) :
    apexAt ((compBase π ρ L).app _ z) = apexAt z :=
  congrArg (fun φ : relativeCones π L ⟶ X => φ.app _ z) (pullback.lift_snd _ _ _)

variable [InnerFibration π] [Quasicategory B] [Quasicategory S]
  {G : Set ((relativeCones (π ≫ ρ) L) _⦋0⦌)}

/-- A class of colimit cocones closed under transport that has a cone initial over each of the
diagrams over `B` contains all of those cones: two of them are joined by an invertible edge,
which is a transport. -/
theorem mem_of_isInitialOver (hσ : IsCoCartesianFibration (π ≫ ρ))
    (hT : ∀ c : Δ[1] ⟶ relativeCones (π ≫ ρ) L, IsCoCartesianPath c →
      c.app _ (stdSimplex.obj₀Equiv.symm 0) ∈ G → c.app _ (stdSimplex.obj₀Equiv.symm 1) ∈ G)
    {z z' : (relativeCones π L) _⦋0⦌} (hz : IsInitialOver (toDiagrams π L) z)
    (hz' : IsInitialOver (toDiagrams π L) z')
    (hzz' : (toDiagrams π L).app _ z = (toDiagrams π L).app _ z')
    (hG : (compBase π ρ L).app _ z ∈ G) : (compBase π ρ L).app _ z' ∈ G := by
  have := hσ.1
  have : Quasicategory (relativeDiagrams π L) := quasicategory_relativeDiagrams
  have := innerFibration_toDiagrams (p := π) (L := L)
  have : Quasicategory (relativeCones π L) := quasicategory_of_innerFibration (toDiagrams π L)
  obtain ⟨E, -, hE⟩ := hz.exists_invertible_lift hz'
    ((Edge.id ((toDiagrams π L).app _ z)).ofEq rfl hzz')
    ((Edge.InvStruct.invStructId ((toDiagrams π L).app _ z)).ofEq rfl)
  obtain ⟨I⟩ := hE
  let c : Δ[1] ⟶ relativeCones (π ≫ ρ) L := SSet.yonedaEquiv.symm E.edge ≫ compBase π ρ L
  have hinv : ∀ f : relativeCones π L ⟶ X, IsCoCartesianEdge (π ≫ ρ)
      (SSet.yonedaEquiv (SSet.yonedaEquiv.symm E.edge ≫ f)) := fun f => by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact isCoCartesianEdge_of_invStruct (π ≫ ρ) ⟨(I.map f).ofEq rfl⟩
  have hc : IsCoCartesianPath c := by
    refine ⟨?_, fun y => ?_⟩
    · rw [apex_comp_compBase]
      exact hinv _
    · rw [← comp_evalAt, Category.assoc, Category.assoc, compBase, pullback.lift_fst_assoc]
      exact hinv _
  have hc₀ : c.app _ (stdSimplex.obj₀Equiv.symm 0) = (compBase π ρ L).app _ z :=
    congrArg ((compBase π ρ L).app _) ((yonedaEquiv_symm_app_zero _).trans E.src_eq)
  have hc₁ : c.app _ (stdSimplex.obj₀Equiv.symm 1) = (compBase π ρ L).app _ z' :=
    congrArg ((compBase π ρ L).app _) ((yonedaEquiv_symm_app_one _).trans E.tgt_eq)
  exact hc₁ ▸ hT c hc (hc₀ ▸ hG)

end relativeCones

open relativeCones

variable [InnerFibration π] [Quasicategory B] [Quasicategory S]
  {G : Set ((relativeCones (π ≫ ρ) L) _⦋0⦌)} {P : Set (((ihom K).obj X) _⦋0⦌)} {E : Set (K _⦋1⦌)}

/-- **Colimits of sections over `B` sending given edges to edges coCartesian over `S`** exist and
are computed vertex by vertex, by cocones in the class. -/
theorem exists_isColimitCocone_sections_comp (hσ : IsCoCartesianFibration (π ≫ ρ))
    (hG : ∀ z ∈ G, IsColimitInFibre z)
    (hT : ∀ c : Δ[1] ⟶ relativeCones (π ≫ ρ) L, IsCoCartesianPath c →
      c.app _ (stdSimplex.obj₀Equiv.symm 0) ∈ G → c.app _ (stdSimplex.obj₀Equiv.symm 1) ∈ G)
    (hw : ∀ w : (relativeDiagrams π L) _⦋0⦌, ∃ z, (toDiagrams π L).app _ z = w ∧
      IsInitialOver (toDiagrams π L) z ∧ (compBase π ρ L).app _ z ∈ G)
    (hP : ∀ v ∈ (sections π u).obj (op ⦋0⦌), (v ∈ P ↔
      ∀ e ∈ E, IsCoCartesianEdge (π ≫ ρ) (((homVertexEquiv K X).symm v).app _ e)))
    (d : L ⟶ (fullSections π u P : SSet.{u})) :
    ∃ (h : L ⊗ Δ[1] ⟶ (fullSections π u P : SSet.{u}))
      (x : (fullSections π u P : SSet.{u}) _⦋0⦌),
      ι₀ ≫ h = d ∧ IsColimitCocone h x ∧
        ∀ (k : K _⦋0⦌) (z : (relativeCones (π ≫ ρ) L) _⦋0⦌),
          coneAt z = lift (SSet.const k) (𝟙 _) ≫
            MonoidalClosed.uncurry (h ≫ (fullSections π u P).ι) →
          apexAt z = ((homVertexEquiv K X).symm x.1).app _ k → z ∈ G := by
  let inc : (fullSections π u P : SSet.{u}) ⟶ (sections π u : SSet.{u}) :=
    Subcomplex.homOfLE inf_le_left
  obtain ⟨h, x, hd, hh, hk⟩ := exists_isColimitCocone_sections (d ≫ inc)
    fun w _ _ k => by
    obtain ⟨z, hz, hzi, -⟩ := hw (w.app _ k)
    exact ⟨z, hz, hzi⟩
  -- the cones found are in the class
  have hk' : ∀ (k : K _⦋0⦌) (z : (relativeCones (π ≫ ρ) L) _⦋0⦌),
      coneAt z = lift (SSet.const k) (𝟙 _) ≫ MonoidalClosed.uncurry (h ≫ (sections π u).ι) →
      apexAt z = ((homVertexEquiv K X).symm x.1).app _ k → z ∈ G := fun k z hz hza => by
    obtain ⟨z', hz', hza', hi'⟩ := hk k
    obtain ⟨z₀, hz₀, hi₀, hG₀⟩ := hw ((toDiagrams π L).app _ z')
    obtain rfl : z = (compBase π ρ L).app _ z' := vertex_ext
      (hz.trans (hz'.symm.trans (coneAt_compBase z').symm))
      (hza.trans (hza'.symm.trans (apexAt_compBase z').symm))
    exact mem_of_isInitialOver hσ hT hi₀ hi' hz₀ hG₀
  obtain ⟨hx, -⟩ := id hh
  have hx' : MonoidalClosed.uncurry (SSet.const (X := L) x ≫ (sections π u).ι) =
      fst K L ≫ (homVertexEquiv K X).symm x.1 := by
    refine MonoidalClosed.curry_injective ?_
    rw [MonoidalClosed.curry_uncurry, const_comp]
    conv_lhs => rw [show (sections π u).ι.app _ x = x.1 from rfl,
      ← (homVertexEquiv K X).apply_symm_apply x.1]
    ext m t
    apply Functor.functorHom_ext
    intro Y f
    rfl
  let H := MonoidalClosed.uncurry (h ≫ (sections π u).ι)
  have hbase : ((homVertexEquiv K X).symm x.1) ≫ π = u := by
    have hxm := (vertex_mem_fibre_iff _ _ _).1 x.2
    exact (homVertexEquiv K B).injective ((congrArg (((ihom K).map π).app _)
      ((homVertexEquiv K X).apply_symm_apply x.1)).trans hxm)
  -- the family of the cones at all vertices
  obtain ⟨c, hcone, hapex⟩ := relativeCones.exists_hom (p := π) (L := L) (T := K)
    (lift (fst _ _ ≫ snd L K) (lift (fst _ _ ≫ fst L K) (snd _ _)) ≫ H)
    ((homVertexEquiv K X).symm x.1) (by
      have e : K ◁ ι₁ ≫ H = fst K L ≫ (homVertexEquiv K X).symm x.1 := by
        rw [← MonoidalClosed.uncurry_natural_left, ← Category.assoc, hx]
        exact hx'
      ext m ⟨l, k⟩
      exact congrArg (fun φ : K ⊗ L ⟶ X => φ.app m (k, l)) e)
    (by rw [Category.assoc, uncurry_sections_comp, hbase]; rfl)
  let cS : K ⟶ relativeCones (π ≫ ρ) L := c ≫ compBase π ρ L
  have hcS : cone cS = lift (fst _ _ ≫ snd L K) (lift (fst _ _ ≫ fst L K) (snd _ _)) ≫ H := by
    rw [cone_comp_compBase, hcone]
  have haS : apex cS = (homVertexEquiv K X).symm x.1 := by rw [apex_comp_compBase, hapex]
  have hcv : ∀ k, cS.app _ k ∈ G := fun k => hk' k _
    (by
      rw [coneAt_app, hcS]
      ext m ⟨l, t⟩
      rfl)
    (congrArg (fun φ : K ⟶ X => φ.app _ k) haS)
  have hxP : x.1 ∈ P := by
    refine (hP x.1 x.2).2 fun e he => ?_
    have hedge := isCoCartesianEdge_apex hσ hG hT (SSet.yonedaEquiv.symm e ≫ cS) (hcv _) (hcv _)
      fun l => by
      have hdl : (d.app _ l).1 ∈ P := (vertex_mem_fullSubcomplex_iff _).1 (d.app _ l).2.2
      have hl := (hP _ (d.app _ l).2.1).1 hdl e he
      rw [show (d.app _ l).1 = (d ≫ inc ≫ (sections π u).ι).app _ l from rfl,
        homVertexEquiv_symm_app_eq_lift_comp_uncurry, ← SSet.yonedaEquiv.apply_symm_apply e,
        ← SSet.yonedaEquiv_comp] at hl
      convert hl using 2
      rw [diagram_comp_toDiagrams]
      have e₀ : MonoidalClosed.uncurry (d ≫ inc ≫ (sections π u).ι) = K ◁ ι₀ ≫ H := by
        rw [← Category.assoc, ← hd, Category.assoc, MonoidalClosed.uncurry_natural_left]
      rw [e₀, cone_natural, hcS]
      ext m t
      rfl
    rw [← SSet.yonedaEquiv.apply_symm_apply e, ← SSet.yonedaEquiv_comp, ← haS]
    rwa [apex, Category.assoc] at hedge
  have hhP : ∀ b, h.app _ b ∈ Subtype.val ⁻¹' P := by
    rintro ⟨l, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact (congrArg (fun φ : L ⟶ (sections π u : SSet.{u}) => (φ.app _ l).1 ∈ P) hd).mpr
        ((vertex_mem_fullSubcomplex_iff _).1 (d.app _ l).2.2)
    · refine (congrArg (fun φ : L ⟶ (sections π u : SSet.{u}) => (φ.app _ l).1 ∈ P) hx).mpr ?_
      rw [const_app_vertex]
      exact hxP
  let Q : Set ((sections π u : SSet.{u}) _⦋0⦌) := Subtype.val ⁻¹' P
  let iso : (fullSubcomplex (sections π u : SSet.{u}) Q : SSet.{u}) ≅ fullSections π u P :=
    { hom := Subcomplex.lift ((fullSubcomplex _ Q).ι ≫ (sections π u).ι) (by
        rintro m _ ⟨y, rfl⟩
        exact ⟨y.1.2, fun f => y.2 f⟩)
      inv := Subcomplex.lift inc (by
        rintro m _ ⟨y, rfl⟩
        exact fun f => y.2.2 f) }
  let hQ : L ⊗ Δ[1] ⟶ (fullSubcomplex (sections π u : SSet.{u}) Q : SSet.{u}) :=
    Subcomplex.lift h (range_le_fullSubcomplex h hhP)
  let xQ : (fullSubcomplex (sections π u : SSet.{u}) Q : SSet.{u}) _⦋0⦌ :=
    ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hxP⟩
  refine ⟨hQ ≫ iso.hom, iso.hom.app _ xQ, ?_,
    (isColimitCocone_of_comp_fullSubcomplex_ι hQ xQ hh).comp_iso iso,
    fun k z hz hza => hk' k z (hz.trans ?_) hza⟩
  · ext m l
    exact Subtype.ext (congrArg (fun φ : L ⟶ (sections π u : SSet.{u}) => (φ.app m l).1) hd)
  · rfl

end InfinityCat
