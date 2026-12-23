import Canon.Lemmas.InfinityCat.Limits.FibreLimits
import Canon.Lemmas.InfinityCat.SectionColimit

/-!
# Limits in simplicial sets of sections

A cone of sections of `p : X ⟶ S` over `u : K ⟶ S` is final among the cones over its diagram as
soon as its value at every vertex of `K` is final over its diagram, and a diagram of sections has
such a cone as soon as there are cones of this kind on all diagrams over `S` (Lurie, *Higher topos
theory*, Proposition 5.1.2.2, dualised).

## Main results

* `InfinityCat.isStronglyFinal_sections`: a pointwise final section is strongly final.
* `InfinityCat.isFinalCone_sections`: limits of sections are computed vertex by vertex.
* `InfinityCat.exists_isFinalCone_sections_of_diagram`, `InfinityCat.exists_isFinalCone_sections`:
  they exist.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S Z K L : SSet.{u}} {p : X ⟶ S} {u : K ⟶ S}

/-- A section all of whose values are final over the base is strongly final among the
sections. -/
theorem isStronglyFinal_sections {π : Z ⟶ S} {u : K ⟶ S}
    (x : (sections π u : SSet.{u}) _⦋0⦌)
    (hx : ∀ k : K _⦋0⦌, IsFinalOver π (((homVertexEquiv K Z).symm x.1).app _ k)) :
    IsStronglyFinal x := by
  intro n σ hσ
  let A : (K ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[n + 1] : Subcomplex.{u} _).preimage (snd K Δ[n + 1])
  let e : (A : SSet.{u}) ⟶ K ⊗ (∂Δ[n + 1] : SSet.{u}) :=
    lift (A.ι ≫ fst _ _) (Subcomplex.lift (A.ι ≫ snd _ _) (by
      rintro d _ ⟨q, rfl⟩
      exact q.2))
  let G : K ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ Z := MonoidalClosed.uncurry (σ ≫ (sections π u).ι)
  have hA : ∀ b : (K ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    change b.2 ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌)
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  obtain ⟨F, hF, hFπ⟩ := IsFinalOver.exists_extension A hA (e ≫ G) (fst _ _ ≫ u)
    (by
      rw [Category.assoc, uncurry_sections_comp, ← Category.assoc, lift_fst, Category.assoc])
    fun m b hb hbA => by
      -- the last vertex of a simplex outside the boundary projects to the last vertex
      have h₀ : ((K ⊗ Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b).2 =
          (boundaryVertex.{u} n (Fin.last (n + 1))).1 := by
        have hs : Function.Surjective (stdSimplex.asOrderHom b.2) := by
          by_contra h
          exact hbA h
        obtain ⟨l, hl⟩ := hs (Fin.last _)
        refine stdSimplex.ext _ _ fun i => ?_
        exact le_antisymm (Fin.le_last _)
          (hl.ge.trans ((stdSimplex.asOrderHom b.2).monotone (Fin.le_last l)))
      convert hx ((K ⊗ Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b).1
        using 1
      rw [show x.1 = (σ ≫ (sections π u).ι).app _ (boundaryVertex n (Fin.last (n + 1))) by rw [← hσ]; rfl,
        homVertexEquiv_symm_app_eq_lift_comp_uncurry]
      exact congrArg (G.app _) (Prod.ext rfl (Subtype.ext h₀))
  obtain ⟨τ, hτ⟩ := exists_hom_sections F hFπ
  refine ⟨τ, sections_hom_ext ?_⟩
  rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hτ]
  ext d ⟨k, z⟩
  exact congrArg (fun φ : (A : SSet.{u}) ⟶ Z => φ.app d ⟨(k, z.1), z.2⟩) hF

namespace relativeLimitCones

/-- A vertex is determined by its cone and its apex. -/
theorem vertex_ext {z z' : (relativeLimitCones p L) _⦋0⦌} (h₁ : coneAt z = coneAt z')
    (h₂ : apexAt z = apexAt z') : z = z' := by
  refine SSet.yonedaEquiv.symm.injective (hom_ext ?_ (SSet.yonedaEquiv.injective ?_))
  · have h : ∀ w : (relativeLimitCones p L) _⦋0⦌,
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

end relativeLimitCones

open relativeLimitCones

/-- **A cone of sections is final among the cones over its diagram** when at each vertex it gives
a cone final over its diagram. -/
theorem isFinalCone_sections {h : L ⊗ Δ[1] ⟶ (sections p u : SSet.{u})}
    {x : (sections p u : SSet.{u}) _⦋0⦌}
    (hk : ∀ (k : K _⦋0⦌) (z : (relativeLimitCones p L) _⦋0⦌),
      coneAt z = lift (const k) (𝟙 _) ≫ MonoidalClosed.uncurry (h ≫ (sections p u).ι) →
      apexAt z = ((homVertexEquiv K X).symm x.1).app _ k → IsFinalOver (toDiagrams p L) z) :
    IsFinalCone h x := by
  intro n G v h₀ h₁ hσG hσv
  let Y : SSet.{u} := (∂Δ[n + 1] : SSet.{u})
  let Gu := MonoidalClosed.uncurry (G ≫ (sections p u).ι)
  let vu := MonoidalClosed.uncurry (v ≫ (sections p u).ι)
  let q : L ⟶ (sections p u : SSet.{u}) := ι₁ ≫ h
  let qu := MonoidalClosed.uncurry (q ≫ (sections p u).ι)
  have hG₁ : K ◁ ι₁ ≫ Gu = K ◁ fst L Y ≫ qu := by
    rw [← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left,
      ← Category.assoc, h₁, Category.assoc]
  have hG₀ : K ◁ ι₀ ≫ Gu = K ◁ snd L Y ≫ vu := by
    rw [← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left,
      ← Category.assoc, h₀, Category.assoc]
  obtain ⟨c, hcone, hapex⟩ := relativeLimitCones.exists_hom (p := p) (L := L)
    (familyShuffle L K Y ≫ Gu) vu
    (by
      ext d ⟨l, ⟨k, y⟩⟩
      exact congrArg (fun φ : K ⊗ (L ⊗ Y) ⟶ X => φ.app d (k, (l, y))) hG₀)
    (by rw [Category.assoc, uncurry_sections_comp, uncurry_sections_comp]; rfl)
  obtain ⟨dg, hdg, hdb⟩ := exists_family_diagrams q
  have hcd : c ≫ toDiagrams p L = fst K Y ≫ dg := by
    refine relativeDiagrams.hom_ext ?_ ?_
    · rw [diagram_comp_toDiagrams, hcone, relativeDiagrams.diagram_natural, hdg]
      ext d ⟨l, ⟨k, y⟩⟩
      exact congrArg (fun φ : K ⊗ (L ⊗ Y) ⟶ X => φ.app d (k, (l, y))) hG₁
    · rw [base_comp_toDiagrams, hapex, uncurry_sections_comp, relativeDiagrams.base,
        Category.assoc]
      exact congrArg (fst K Y ≫ ·) hdb.symm
  obtain ⟨σ', hσ'⟩ := exists_hom_sections c hcd
  let b : Y _⦋0⦌ := boundaryVertex n (Fin.last (n + 1))
  obtain ⟨τ, hτ⟩ := isStronglyFinal_sections (σ'.app _ b) (fun k => by
    rw [show (σ'.app _ b).1 = (σ' ≫ (sections (toDiagrams p L) dg).ι).app _ b from rfl,
      homVertexEquiv_symm_app_eq_lift_comp_uncurry, hσ']
    change IsFinalOver _ (c.app _ ((k, b) : (K ⊗ Y) _⦋0⦌))
    refine hk k _ ?_ ?_
    · refine (coneAt_app c ((k, b) : (K ⊗ Y) _⦋0⦌)).trans ?_
      rw [hcone]
      ext d ⟨l, t⟩
      have e := congrArg (fun φ : L ⊗ Δ[1] ⟶ (sections p u : SSet.{u}) => (φ.app d (l, t)).1) hσG
      exact congrArg (fun w => ((ihom.ev K).app X).app d
        (((const k : L ⊗ Δ[1] ⟶ K).app d (l, t)), w)) e
    · rw [relativeLimitCones.apexAt]
      refine (congrArg (fun φ : K ⊗ Y ⟶ X => φ.app _ (k, b)) hapex).trans ?_
      rw [← hσv, show (v.app _ b).1 = (v ≫ (sections p u).ι).app _ b from rfl,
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
  refine ⟨G', v', ?_, ?_, ?_, ?_⟩
  · refine sections_hom_ext ?_
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hG']
    ext d ⟨k, ⟨⟨l, y⟩, t⟩⟩
    exact congrArg (fun φ : (L ⊗ (K ⊗ Y)) ⊗ Δ[1] ⟶ X => φ.app d ((l, (k, y)), t))
      ((cone_natural (K ◁ ∂Δ[n + 1].ι) c').symm.trans ((congrArg cone hc'c).trans hcone))
  · refine sections_hom_ext ?_
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hv', ← Category.assoc, hc'c]
    exact hapex
  · refine sections_hom_ext ?_
    rw [Category.assoc, Category.assoc, MonoidalClosed.uncurry_natural_left ι₀,
      MonoidalClosed.uncurry_natural_left (snd L Δ[n + 1]), hG', hv']
    ext d ⟨k, ⟨l, y⟩⟩
    exact congrArg (fun φ : L ⊗ (K ⊗ Δ[n + 1]) ⟶ X => φ.app d (l, (k, y))) (ι₀_cone c')
  · refine sections_hom_ext ?_
    rw [Category.assoc, Category.assoc, MonoidalClosed.uncurry_natural_left ι₁,
      MonoidalClosed.uncurry_natural_left (fst L Δ[n + 1]), hG']
    ext d ⟨k, ⟨l, y⟩⟩
    exact (congrArg (fun φ : L ⊗ (K ⊗ Δ[n + 1]) ⟶ X => φ.app d (l, (k, y)))
      ((diagram_comp_toDiagrams c').symm.trans ((congrArg relativeDiagrams.diagram hc'd).trans
        (relativeDiagrams.diagram_natural _ _)))).trans
      (congrArg (fun φ : L ⊗ K ⟶ X => φ.app d (l, k)) hdg)

/-- **Limits of sections exist** when the diagrams of a diagram of sections at the vertices have
cones final over them; they are then computed vertex by vertex, by cones with any further
property that those cones have. -/
theorem exists_isFinalCone_sections_of_diagram (q : L ⟶ (sections p u : SSet.{u}))
    {Q : (relativeLimitCones p L) _⦋0⦌ → Prop}
    (hw : ∀ dg : K ⟶ relativeDiagrams p L, relativeDiagrams.diagram dg =
        lift (snd L K) (fst L K) ≫ MonoidalClosed.uncurry (q ≫ (sections p u).ι) →
      ∀ k : K _⦋0⦌, ∃ z, (toDiagrams p L).app _ z = dg.app _ k ∧
        IsFinalOver (toDiagrams p L) z ∧ Q z) :
    ∃ (h : L ⊗ Δ[1] ⟶ (sections p u : SSet.{u})) (x : (sections p u : SSet.{u}) _⦋0⦌),
      ι₁ ≫ h = q ∧ ι₀ ≫ h = const x ∧ IsFinalCone h x ∧ ∀ k : K _⦋0⦌, ∃ z : (relativeLimitCones p L) _⦋0⦌,
        coneAt z = lift (const k) (𝟙 _) ≫ MonoidalClosed.uncurry (h ≫ (sections p u).ι) ∧
        apexAt z = ((homVertexEquiv K X).symm x.1).app _ k ∧
        IsFinalOver (toDiagrams p L) z ∧ Q z := by
  obtain ⟨dg, hdg, hdb⟩ := exists_family_diagrams q
  choose χ hχ hχi hχQ using fun k : K _⦋0⦌ => hw dg hdg k
  obtain ⟨f, hf⟩ := exists_hom_vertexSubcomplex χ
  obtain ⟨c, hcf, hcd⟩ := IsFinalOver.exists_extension (vertexSubcomplex K)
    mem_vertexSubcomplex f dg
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => by
      obtain ⟨v, rfl⟩ := exists_eq_map_const y
      change (toDiagrams p L).app d (f.app d _) = dg.app d (K.map _ v)
      refine (congrArg ((toDiagrams p L).app d) (NatTrans.naturality_apply f
        (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (⟨v, mem_vertexSubcomplex v⟩ : (vertexSubcomplex K : SSet.{u}) _⦋0⦌))).trans ?_
      rw [hf, NatTrans.naturality_apply, hχ]
      exact (NatTrans.naturality_apply dg _ v).symm))
    (fun m b _ _ => by rw [hf]; exact hχi _)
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
  have h₁ : ι₀ ≫ h = const x := by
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
    exact congrArg (fun φ : L ⊗ K ⟶ X => φ.app d (l, k)) (ι₀_cone c)
  have hz : ∀ k, coneAt (c.app _ k) =
      lift (const k) (𝟙 _) ≫ MonoidalClosed.uncurry (h ≫ (sections p u).ι) := fun k => by
    rw [coneAt_app, hh]
    ext d ⟨l, t⟩
    rfl
  have hz' : ∀ k, apexAt (c.app _ k) = ((homVertexEquiv K X).symm x.1).app _ k := fun k => by
    rw [hx]; rfl
  refine ⟨h, x, ?_, h₁, isFinalCone_sections fun k z hzc hza => ?_,
    fun k => ⟨c.app _ k, hz k, hz' k, (hc k).symm ▸ hχi k, (hc k).symm ▸ hχQ k⟩⟩
  · refine sections_hom_ext ?_
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hh]
    ext d ⟨k, l⟩
    exact (congrArg (fun φ : L ⊗ K ⟶ X => φ.app d (l, k))
      ((diagram_comp_toDiagrams c).symm.trans (congrArg relativeDiagrams.diagram hcd))).trans
      (congrArg (fun φ : L ⊗ K ⟶ X => φ.app d (l, k)) hdg)
  · rw [relativeLimitCones.vertex_ext (hzc.trans (hz k).symm) (hza.trans (hz' k).symm), hc]
    exact hχi k

/-- Limits of sections exist when all diagrams over the base have cones final over them; they are
then computed vertex by vertex, by cones with any further property that those cones have. -/
theorem exists_isFinalCone_sections (q : L ⟶ (sections p u : SSet.{u}))
    {Q : (relativeLimitCones p L) _⦋0⦌ → Prop}
    (hw : ∀ w : (relativeDiagrams p L) _⦋0⦌,
      ∃ z, (toDiagrams p L).app _ z = w ∧ IsFinalOver (toDiagrams p L) z ∧ Q z) :
    ∃ (h : L ⊗ Δ[1] ⟶ (sections p u : SSet.{u})) (x : (sections p u : SSet.{u}) _⦋0⦌),
      ι₁ ≫ h = q ∧ ι₀ ≫ h = const x ∧ IsFinalCone h x ∧ ∀ k : K _⦋0⦌, ∃ z : (relativeLimitCones p L) _⦋0⦌,
        coneAt z = lift (const k) (𝟙 _) ≫ MonoidalClosed.uncurry (h ≫ (sections p u).ι) ∧
        apexAt z = ((homVertexEquiv K X).symm x.1).app _ k ∧
        IsFinalOver (toDiagrams p L) z ∧ Q z :=
  exists_isFinalCone_sections_of_diagram q fun _ _ _ => hw _

end InfinityCat
