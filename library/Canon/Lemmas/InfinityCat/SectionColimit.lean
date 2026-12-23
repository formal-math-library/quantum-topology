import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.RelativeColimit
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.VertexSubcomplex

/-!
# Colimits in simplicial sets of sections

A cocone of sections of `p : X ⟶ S` over `u : K ⟶ S` is a colimit cocone as soon as its value at
every vertex of `K` is a cone initial over its diagram, and a diagram of sections has such a
cocone as soon as there are cones of this kind on all diagrams over `S` (Lurie, *Higher topos
theory*, Proposition 5.1.2.2, and *Higher algebra*, Proposition 3.2.2.9).

## Main results

* `InfinityCat.isColimitCocone_sections`: colimits of sections are computed vertex by vertex.
* `InfinityCat.exists_isColimitCocone_sections`: they exist.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S K L : SSet.{u}} {p : X ⟶ S} {u : K ⟶ S}

namespace relativeCones

/-- A vertex is determined by its cone and its apex. -/
theorem vertex_ext {z z' : (relativeCones p L) _⦋0⦌} (h₁ : coneAt z = coneAt z')
    (h₂ : apexAt z = apexAt z') : z = z' := by
  refine SSet.yonedaEquiv.symm.injective (hom_ext ?_ (SSet.yonedaEquiv.injective ?_))
  · have h : ∀ w : (relativeCones p L) _⦋0⦌,
        cone (SSet.yonedaEquiv.symm w) = (fst L Δ[0] ▷ Δ[1]) ≫ coneAt w := fun w => by
      rw [← Category.comp_id (SSet.yonedaEquiv.symm w), cone_natural, coneAt,
        ← comp_whiskerRight_assoc]
      refine congrArg (fun φ => φ ▷ Δ[1] ≫ cone (𝟙 _)) ?_
      have e : SSet.yonedaEquiv.symm w = (const w : (Δ[0] : SSet.{u}) ⟶ _) :=
        SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (SSet.yonedaEquiv_const _).symm)
      rw [e]
      ext d ⟨l, q⟩ <;> rfl
    rw [h, h, h₁]
  · rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact h₂

end relativeCones

open relativeCones

/-- The two-variable map of a family of sections, moved to the shape of a family of cones. -/
noncomputable abbrev familyShuffle (L K T : SSet.{u}) :
    (L ⊗ (K ⊗ T)) ⊗ Δ[1] ⟶ K ⊗ ((L ⊗ T) ⊗ Δ[1]) :=
  lift (fst _ _ ≫ snd _ _ ≫ fst _ _)
    (lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _ ≫ snd _ _)) (snd _ _))

/-- The diagram over the base of a diagram of sections, as a family over `K`. -/
theorem exists_family_diagrams (q : L ⟶ (sections p u : SSet.{u})) :
    ∃ d : K ⟶ relativeDiagrams p L,
      relativeDiagrams.diagram d =
        lift (snd L K) (fst L K) ≫ MonoidalClosed.uncurry (q ≫ (sections p u).ι) ∧
      relativeDiagrams.base d = u :=
  relativeDiagrams.exists_hom _ _ (by
    rw [Category.assoc, uncurry_sections_comp, lift_fst_assoc])

/-- **A cocone of sections is a colimit cocone** when at each vertex it gives a cone initial over
its diagram. -/
theorem isColimitCocone_sections {h : L ⊗ Δ[1] ⟶ (sections p u : SSet.{u})}
    {x : (sections p u : SSet.{u}) _⦋0⦌} (hx : ι₁ ≫ h = const x)
    (hk : ∀ (k : K _⦋0⦌) (z : (relativeCones p L) _⦋0⦌),
      coneAt z = lift (const k) (𝟙 _) ≫ MonoidalClosed.uncurry (h ≫ (sections p u).ι) →
      apexAt z = ((homVertexEquiv K X).symm x.1).app _ k → IsInitialOver (toDiagrams p L) z) :
    IsColimitCocone h x := by
  refine ⟨hx, fun n σ hσ => ?_⟩
  obtain ⟨G, v, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq σ
  let Y : SSet.{u} := (∂Δ[n + 1] : SSet.{u})
  let Gu := MonoidalClosed.uncurry (G ≫ (sections p u).ι)
  let vu := MonoidalClosed.uncurry (v ≫ (sections p u).ι)
  let q : L ⟶ (sections p u : SSet.{u}) := ι₀ ≫ h
  let qu := MonoidalClosed.uncurry (q ≫ (sections p u).ι)
  have hG₀ : K ◁ ι₀ ≫ Gu = K ◁ fst L Y ≫ qu := by
    rw [← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left,
      ← Category.assoc, h₀, Category.assoc]
  have hG₁ : K ◁ ι₁ ≫ Gu = K ◁ snd L Y ≫ vu := by
    rw [← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left,
      ← Category.assoc, h₁, Category.assoc]
  obtain ⟨c, hcone, hapex⟩ := relativeCones.exists_hom (p := p) (L := L) (familyShuffle L K Y ≫ Gu)
    vu
    (by
      ext d ⟨l, ⟨k, y⟩⟩
      exact congrArg (fun φ : K ⊗ (L ⊗ Y) ⟶ X => φ.app d (k, (l, y))) hG₁)
    (by rw [Category.assoc, uncurry_sections_comp, uncurry_sections_comp]; rfl)
  obtain ⟨dg, hdg, hdb⟩ := exists_family_diagrams q
  have hcd : c ≫ toDiagrams p L = fst K Y ≫ dg := by
    refine relativeDiagrams.hom_ext ?_ ?_
    · rw [diagram_comp_toDiagrams, hcone, relativeDiagrams.diagram_natural, hdg]
      ext d ⟨l, ⟨k, y⟩⟩
      exact congrArg (fun φ : K ⊗ (L ⊗ Y) ⟶ X => φ.app d (k, (l, y))) hG₀
    · rw [base_comp_toDiagrams, hapex, uncurry_sections_comp, relativeDiagrams.base,
        Category.assoc]
      exact congrArg (fst K Y ≫ ·) hdb.symm
  obtain ⟨σ', hσ'⟩ := exists_hom_sections c hcd
  obtain ⟨τ, hτ⟩ := isStronglyInitial_sections (σ'.app _ (boundaryVertex n 0)) (fun k => by
    rw [show (σ'.app _ (boundaryVertex n 0)).1 =
        (σ' ≫ (sections (toDiagrams p L) dg).ι).app _ (boundaryVertex n 0) from rfl,
      homVertexEquiv_symm_app_eq_lift_comp_uncurry, hσ']
    change IsInitialOver _ (c.app _ ((k, boundaryVertex n 0) : (K ⊗ Y) _⦋0⦌))
    have hGv := congrArg (fun s => s.1.1) hσ
    have hvv := congrArg (fun s => s.1.2) hσ
    refine hk k _ ?_ ?_
    · refine (coneAt_app c ((k, boundaryVertex n 0) : (K ⊗ Y) _⦋0⦌)).trans ?_
      rw [hcone]
      ext d ⟨l, t⟩
      have e := congrArg (fun φ : (L ⊗ Δ[0]) ⊗ Δ[1] ⟶ (sections p u : SSet.{u}) =>
        (φ.app d ((l, (const (stdSimplex.obj₀Equiv.symm 0) : L ⟶ Δ[0]).app d l), t)).1) hGv
      refine congrArg (fun w => ((ihom.ev K).app X).app d
        (((const k : L ⊗ Δ[1] ⟶ K).app d (l, t)), w)) (Eq.trans ?_ e)
      refine congrArg (fun w => (G.app d ((l, w), t)).1) ?_
      exact (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ Y => φ.app d
        ((const (stdSimplex.obj₀Equiv.symm 0) : L ⟶ Δ[0]).app d l))
          (show SSet.yonedaEquiv.symm (boundaryVertex n 0) = const (boundaryVertex n 0) from
            SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
              (SSet.yonedaEquiv_const _).symm))).symm
    · rw [relativeCones.apexAt]
      refine (congrArg (fun φ : K ⊗ Y ⟶ X => φ.app _ (k, boundaryVertex n 0)) hapex).trans ?_
      have e : v.app _ (boundaryVertex n 0) = x := by
        have e' := congrArg SSet.yonedaEquiv hvv
        refine Eq.trans ?_ (e'.trans (SSet.yonedaEquiv_const x))
        exact ((SSet.yonedaEquiv_comp _ _).trans
          (congrArg (v.app _) (Equiv.apply_symm_apply _ _))).symm
      rw [← e, show (v.app _ (boundaryVertex n 0)).1 =
          (v ≫ (sections p u).ι).app _ (boundaryVertex n 0) from rfl,
        homVertexEquiv_symm_app_eq_lift_comp_uncurry]
      rfl) n σ' rfl
  let c' := MonoidalClosed.uncurry (τ ≫ (sections (toDiagrams p L) dg).ι)
  have hc'd : c' ≫ toDiagrams p L = fst K Δ[n + 1] ≫ dg := uncurry_sections_comp τ
  have hbase : apex c' ≫ p = fst K Δ[n + 1] ≫ u := by
    rw [← base_comp_toDiagrams, hc'd, relativeDiagrams.base, Category.assoc]
    exact congrArg (fst K _ ≫ ·) hdb
  have hc'c : K ◁ ∂Δ[n + 1].ι ≫ c' = c := by
    rw [← MonoidalClosed.uncurry_natural_left, ← Category.assoc, hτ, hσ']
  obtain ⟨v', hv'⟩ := exists_hom_sections (apex c') hbase
  obtain ⟨G', hG'⟩ := exists_hom_sections (π := p) (u := u)
    (lift (lift (snd _ _ ≫ fst _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ snd _ _)))
      (snd _ _ ≫ snd _ _) ≫ cone c' : K ⊗ ((L ⊗ Δ[n + 1]) ⊗ Δ[1]) ⟶ X)
    (by rw [Category.assoc, cone_comp, hbase]; rfl)
  have hG'₀ : ι₀ ≫ G' = fst L Δ[n + 1] ≫ q := by
    refine sections_hom_ext ?_
    rw [Category.assoc, Category.assoc, MonoidalClosed.uncurry_natural_left ι₀,
      MonoidalClosed.uncurry_natural_left (fst L Δ[n + 1]), hG']
    ext d ⟨k, ⟨l, y⟩⟩
    exact (congrArg (fun φ : L ⊗ (K ⊗ Δ[n + 1]) ⟶ X => φ.app d (l, (k, y)))
      ((diagram_comp_toDiagrams c').symm.trans ((congrArg relativeDiagrams.diagram hc'd).trans
        (relativeDiagrams.diagram_natural _ _)))).trans
      (congrArg (fun φ : L ⊗ K ⟶ X => φ.app d (l, k)) hdg)
  have hG'₁ : ι₁ ≫ G' = snd L Δ[n + 1] ≫ v' := by
    refine sections_hom_ext ?_
    rw [Category.assoc, Category.assoc, MonoidalClosed.uncurry_natural_left ι₁,
      MonoidalClosed.uncurry_natural_left (snd L Δ[n + 1]), hG', hv']
    ext d ⟨k, ⟨l, y⟩⟩
    exact congrArg (fun φ : L ⊗ (K ⊗ Δ[n + 1]) ⟶ X => φ.app d (l, (k, y))) (ι₁_cone c')
  refine ⟨altSlice.lift G' v' hG'₀ hG'₁, ?_⟩
  rw [altSlice.comp_lift]
  congr 1
  · refine sections_hom_ext ?_
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hG']
    ext d ⟨k, ⟨⟨l, y⟩, t⟩⟩
    exact congrArg (fun φ : (L ⊗ (K ⊗ Y)) ⊗ Δ[1] ⟶ X => φ.app d ((l, (k, y)), t))
      ((cone_natural (K ◁ ∂Δ[n + 1].ι) c').symm.trans ((congrArg cone hc'c).trans hcone))
  · refine sections_hom_ext ?_
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hv', ← Category.assoc, hc'c]
    exact hapex

/-- Colimits of sections whose values at the vertices satisfy a condition `G` exist when the
diagrams that the given one has at the vertices have such cones, initial over them. -/
theorem exists_isColimitCocone_sections_of (G : (relativeCones p L) _⦋0⦌ → Prop)
    (hG : ∀ z, G z → IsInitialOver (toDiagrams p L) z) (q : L ⟶ (sections p u : SSet.{u}))
    (hw : ∀ d : K ⟶ relativeDiagrams p L,
      relativeDiagrams.diagram d =
        lift (snd L K) (fst L K) ≫ MonoidalClosed.uncurry (q ≫ (sections p u).ι) →
      relativeDiagrams.base d = u → ∀ k : K _⦋0⦌,
        ∃ z, (toDiagrams p L).app _ z = d.app _ k ∧ G z) :
    ∃ (h : L ⊗ Δ[1] ⟶ (sections p u : SSet.{u})) (x : (sections p u : SSet.{u}) _⦋0⦌)
        (c : K ⟶ relativeCones p L),
      ι₀ ≫ h = q ∧ IsColimitCocone h x ∧
        relativeDiagrams.diagram (c ≫ toDiagrams p L) =
          lift (snd L K) (fst L K) ≫ MonoidalClosed.uncurry (q ≫ (sections p u).ι) ∧
        apex c = (homVertexEquiv K X).symm x.1 ∧
        ∀ k : K _⦋0⦌,
          coneAt (c.app _ k) =
              lift (const k) (𝟙 _) ≫ MonoidalClosed.uncurry (h ≫ (sections p u).ι) ∧
            G (c.app _ k) := by
  obtain ⟨dg, hdg, hdb⟩ := exists_family_diagrams q
  choose χ hχ hχi using hw dg hdg hdb
  obtain ⟨f, hf⟩ := exists_hom_vertexSubcomplex χ
  obtain ⟨c, hcf, hcd⟩ := IsInitialOver.exists_extension (vertexSubcomplex K)
    mem_vertexSubcomplex f dg
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => by
      obtain ⟨v, rfl⟩ := exists_eq_map_const y
      change (toDiagrams p L).app d (f.app d _) = dg.app d (K.map _ v)
      refine (congrArg ((toDiagrams p L).app d) (NatTrans.naturality_apply f
        (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (⟨v, mem_vertexSubcomplex v⟩ : (vertexSubcomplex K : SSet.{u}) _⦋0⦌))).trans ?_
      rw [hf, NatTrans.naturality_apply, hχ]
      exact (NatTrans.naturality_apply dg _ v).symm))
    (fun m b _ _ => by rw [hf]; exact hG _ (hχi _))
  have hc : ∀ k, c.app _ k = χ k := fun k =>
    (congrArg (fun φ : (vertexSubcomplex K : SSet.{u}) ⟶ _ =>
      φ.app _ ⟨k, mem_vertexSubcomplex k⟩) hcf).trans (hf k)
  have hbase : apex c ≫ p = u := by
    rw [← base_comp_toDiagrams, hcd, hdb]
  obtain ⟨x, hx⟩ : ∃ x : (sections p u : SSet.{u}) _⦋0⦌,
      (homVertexEquiv K X).symm x.1 = apex c := by
    refine ⟨⟨homVertexEquiv K X (apex c), ?_⟩, (homVertexEquiv K X).symm_apply_apply _⟩
    rw [vertex_mem_fibre_iff]
    exact congrArg (homVertexEquiv K S) hbase
  obtain ⟨h, hh⟩ := exists_hom_sections (π := p) (u := u)
    (lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _) ≫ cone c :
      K ⊗ (L ⊗ Δ[1]) ⟶ X)
    (by rw [Category.assoc, cone_comp, hbase]; rfl)
  have h₁ : ι₁ ≫ h = const x := by
    refine sections_hom_ext ?_
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hh]
    have e : MonoidalClosed.uncurry (SSet.const (X := L) x ≫ (sections p u).ι) =
        fst K L ≫ apex c := by
      have e' : SSet.const (X := L) x ≫ (sections p u).ι =
          SSet.const (homVertexEquiv K X (apex c)) := by
        rw [const_comp, ← hx, Equiv.apply_symm_apply]
        rfl
      rw [e']
      refine MonoidalClosed.curry_injective ?_
      rw [MonoidalClosed.curry_uncurry]
      ext m t
      apply Functor.functorHom_ext
      intro Y f
      rfl
    rw [e]
    ext d ⟨k, l⟩
    exact congrArg (fun φ : L ⊗ K ⟶ X => φ.app d (l, k)) (ι₁_cone c)
  have hz : ∀ k, coneAt (c.app _ k) =
      lift (const k) (𝟙 _) ≫ MonoidalClosed.uncurry (h ≫ (sections p u).ι) := fun k => by
    rw [coneAt_app, hh]
    ext d ⟨l, t⟩
    rfl
  have hz' : ∀ k, apexAt (c.app _ k) = ((homVertexEquiv K X).symm x.1).app _ k := fun k => by
    rw [hx]; rfl
  refine ⟨h, x, c, ?_, isColimitCocone_sections h₁ fun k z hzc hza => ?_, ?_, hx.symm,
    fun k => ⟨hz k, (hc k).symm ▸ hχi k⟩⟩
  · refine sections_hom_ext ?_
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hh]
    ext d ⟨k, l⟩
    exact (congrArg (fun φ : L ⊗ K ⟶ X => φ.app d (l, k))
      ((diagram_comp_toDiagrams c).symm.trans (congrArg relativeDiagrams.diagram hcd))).trans
      (congrArg (fun φ : L ⊗ K ⟶ X => φ.app d (l, k)) hdg)
  · rw [relativeCones.vertex_ext (hzc.trans (hz k).symm) (hza.trans (hz' k).symm), hc]
    exact hG _ (hχi k)
  · exact (congrArg relativeDiagrams.diagram hcd).trans hdg

/-- **Colimits of sections exist** when the diagrams that the given one has at the vertices have
cones initial over them; they are then computed vertex by vertex. -/
theorem exists_isColimitCocone_sections (q : L ⟶ (sections p u : SSet.{u}))
    (hw : ∀ d : K ⟶ relativeDiagrams p L,
      relativeDiagrams.diagram d =
        lift (snd L K) (fst L K) ≫ MonoidalClosed.uncurry (q ≫ (sections p u).ι) →
      relativeDiagrams.base d = u → ∀ k : K _⦋0⦌,
        ∃ z, (toDiagrams p L).app _ z = d.app _ k ∧ IsInitialOver (toDiagrams p L) z) :
    ∃ (h : L ⊗ Δ[1] ⟶ (sections p u : SSet.{u})) (x : (sections p u : SSet.{u}) _⦋0⦌),
      ι₀ ≫ h = q ∧ IsColimitCocone h x ∧ ∀ k : K _⦋0⦌, ∃ z : (relativeCones p L) _⦋0⦌,
        coneAt z = lift (const k) (𝟙 _) ≫ MonoidalClosed.uncurry (h ≫ (sections p u).ι) ∧
        apexAt z = ((homVertexEquiv K X).symm x.1).app _ k ∧
        IsInitialOver (toDiagrams p L) z := by
  obtain ⟨h, x, c, hq, hh, -, hcx, hc⟩ := exists_isColimitCocone_sections_of
    (IsInitialOver (toDiagrams p L)) (fun _ => id) q hw
  refine ⟨h, x, hq, hh, fun k => ⟨c.app _ k, (hc k).1, ?_, (hc k).2⟩⟩
  rw [← hcx]
  rfl

end InfinityCat
