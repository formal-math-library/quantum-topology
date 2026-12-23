import Canon.AlgebraicTopology.Quasicategory.Stable.VerdierQuotient.StableSubcategory
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder
import Canon.Lemmas.SSet.CoconeSpaceNerve

/-!
# Closure under colimits and fibres

In a stable infinity-category a zero object is a colimit of the empty diagram and a cofibre is a
colimit of a span.  So a class of objects closed under small colimits and fibres spans a stable
subcategory, and generation may be phrased with either.

## Main results

* `InfinityCat.exists_colimitCocone_of_isPushoutSquare`: pushout squares give colimits of spans.
* `InfinityCat.isStableSubcategory_of_colimits`: the stable subcategory.
-/

universe w u

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X : SSet.{u}}

/-- The vertices of an edge are its two ends. -/
theorem mem_endpoints {a b : X _⦋0⦌} (e : Edge a b) (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) v ∈ ({a, b} : Set (X _⦋0⦌)) := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases i
  · refine Or.inl (Eq.trans ?_ e.src_eq)
    exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => X.map φ.op e.edge)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => by fin_cases k; rfl)))
  · refine Or.inr (Eq.trans ?_ e.tgt_eq)
    exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => X.map φ.op e.edge)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => by fin_cases k; rfl)))

/-- The vertices of a span are its three objects. -/
theorem mem_hornSpan_vertices {x'' x y'' : X _⦋0⦌} (g'' : Edge x'' x) (f'' : Edge x'' y'')
    (k : (Λ[2, 0] : SSet.{u}) _⦋0⦌) :
    (hornSpan g'' f'').app (op ⦋0⦌) k ∈ ({x'', x, y''} : Set (X _⦋0⦌)) := by
  have h₁ : horn₂₀.ι₀₁ ≫ hornSpan g'' f'' = SSet.yonedaEquiv.symm g''.edge :=
    horn₂₀.isPushout.inl_desc _ _ _
  have h₂ : horn₂₀.ι₀₂ ≫ hornSpan g'' f'' = SSet.yonedaEquiv.symm f''.edge :=
    horn₂₀.isPushout.inr_desc _ _ _
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, k.1 = stdSimplex.obj₀Equiv.symm j :=
    ⟨_, (stdSimplex.obj₀Equiv.symm_apply_apply k.1).symm⟩
  have key : ∀ (e : (Δ[1] : SSet.{u}) ⟶ (Λ[2, 0] : SSet.{u})) (v), (e.app (op ⦋0⦌) v).1 = k.1 →
      (e ≫ hornSpan g'' f'').app (op ⦋0⦌) v = (hornSpan g'' f'').app (op ⦋0⦌) k := fun e v h =>
    congrArg ((hornSpan g'' f'').app (op ⦋0⦌)) (Subtype.ext h)
  fin_cases j
  · rw [← key horn₂₀.ι₀₁ (stdSimplex.obj₀Equiv.symm 0)
      (hj ▸ SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl), h₁]
    rcases mem_endpoints g'' (stdSimplex.obj₀Equiv.symm 0) with h | h <;> simp_all
  · rw [← key horn₂₀.ι₀₁ (stdSimplex.obj₀Equiv.symm 1)
      (hj ▸ SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl), h₁]
    rcases mem_endpoints g'' (stdSimplex.obj₀Equiv.symm 1) with h | h <;> simp_all
  · rw [← key horn₂₀.ι₀₂ (stdSimplex.obj₀Equiv.symm 1)
      (hj ▸ SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl), h₂]
    rcases mem_endpoints f'' (stdSimplex.obj₀Equiv.symm 1) with h | h <;> simp_all

/-- The apex of a cocone is the last corner of its squares. -/
theorem coconeApex_of_squareTriangle {K : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌)
    (e : Δ[1] ⟶ K) {a y : X _⦋0⦌} (h : Edge a y)
    (hs : squareTriangle (coconeSquare c e) 0 = X.σ 1 h.edge) : coconeApex c = y := by
  rw [coconeSquare_eq_cylinder, squareTriangle, SSet.yonedaEquiv_comp] at hs
  have h₁ := congrArg (fun s => X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op s) hs
  rw [← NatTrans.naturality_apply, NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h₁
  have h₂ : X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op (X.σ 1 h.edge) = y := by
    refine Eq.trans ?_ h.tgt_eq
    exact (Functor.map_comp_apply X _ _ _).symm.trans (congrArg
      (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => X.map φ.op h.edge)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => by fin_cases k; rfl))))
  have h₃ := congrArg (fun φ : K ⟶ X => φ.app (op ⦋0⦌) (e.app _ (stdSimplex.obj₀Equiv.symm 1)))
    (ι₁_coconeCylinder c)
  refine (const_app_vertex _ _).symm.trans (h₃.symm.trans (Eq.trans ?_ (h₁.trans h₂)))
  refine congrArg ((coconeCylinder c).app (op ⦋0⦌)) (Prod.ext ?_ ?_)
  · refine congrArg (e.app _) ?_
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl
  · exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl

/-- The last corner of a pushout square is a colimit of a span on the other three. -/
theorem exists_colimitCocone_of_isPushoutSquare {x'' x y'' y : X _⦋0⦌} {f'' : Edge x'' y''}
    {g : Edge y'' y} {g'' : Edge x'' x} {f : Edge x y} {h : Edge x'' y}
    {τ₁ : Edge.CompStruct f'' g h} {τ₂ : Edge.CompStruct g'' f h}
    (hp : IsPushoutSquare τ₁ τ₂) :
    ∃ (p : (Λ[2, 0] : SSet.{u}) ⟶ X) (c : (coconeSpace p) _⦋0⦌), SSet.IsColimitCocone c ∧
      coconeApex c = y ∧ ∀ k, p.app (op ⦋0⦌) k ∈ ({x'', x, y''} : Set (X _⦋0⦌)) := by
  obtain ⟨c, -, e₀, -, -, hc⟩ := hp
  exact ⟨_, c, hc, coconeApex_of_squareTriangle c _ h e₀, mem_hornSpan_vertices _ _⟩

/-- **A class of objects of a stable infinity-category that is closed under small colimits and
fibres spans a stable subcategory.** -/
theorem isStableSubcategory_of_colimits (hC : IsStableCategory X) (P : X _⦋0⦌ → Prop)
    (hcol : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X)
      (c : (SSet.coconeSpace p) _⦋0⦌), SSet.IsColimitCocone c →
        (∀ k : K _⦋0⦌, P (p.app _ k)) → P (SSet.coconeApex c))
    (hfib : ∀ ⦃f x z y : X _⦋0⦌⦄ ⦃a : Edge f z⦄ ⦃b : Edge z y⦄ ⦃i : Edge f x⦄ ⦃g : Edge x y⦄
      ⦃h : Edge f y⦄ (τ₁ : Edge.CompStruct a b h) (τ₂ : Edge.CompStruct i g h),
        IsZeroVertex X z → IsPullbackSquare τ₁ τ₂ → P x → P y → P f) :
    IsStableSubcategory X P := by
  have hzero : ∀ z, IsZeroVertex X z → P z := fun z hz => by
    let E : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
    have hE : Limits.IsInitial E := SSet.Subcomplex.isInitialBot
    obtain ⟨c, hc⟩ := (coconeApex_bijective_of_isInitial hE (hE.to X)).2 z
    exact hc ▸ hcol E (fun n => by
        have : IsEmpty (E.obj n) := ⟨fun x => x.2⟩
        infer_instance) _ c
      ((isColimitCocone_iff_isHomInitial_of_isInitial hE _ c).2 (hc.symm ▸ hz.1))
      fun k => k.2.elim
  obtain ⟨z, hz⟩ := hC.exists_zero
  refine ⟨⟨z, hz, hzero z hz⟩, fun x'' x y g'' hg hx'' hx => ?_,
    fun _ _ _ _ _ _ _ _ _ τ₁ τ₂ hz hp hx hy => hfib τ₁ τ₂ hz hp hx hy⟩
  obtain ⟨y'', f'', g, f, h, τ₁, τ₂, hy'', hp⟩ := hg
  obtain ⟨p, c, hc, rfl, hv⟩ := exists_colimitCocone_of_isPushoutSquare hp
  refine hcol _ (fun _ => inferInstance) p c hc fun k => ?_
  rcases hv k with e | e | e <;> rw [e]
  exacts [hx'', hx, hzero _ hy'']

end InfinityCat
