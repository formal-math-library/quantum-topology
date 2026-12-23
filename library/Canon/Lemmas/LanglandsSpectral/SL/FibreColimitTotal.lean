import Canon.Lemmas.InfinityCat.RelativeColimitTransport

/-!
# Colimit cocones in a fibre are colimit cocones in the total space

Let `p : X ⟶ S` be a coCartesian fibration over a quasicategory whose transports keep colimit
cocones of a shape `L`, and `s` a vertex of `S` that is the colimit of the constant diagram of
this shape.  A colimit cocone in the fibre over `s` is then a colimit cocone in `X` (Lurie,
*Higher topos theory*, Propositions 4.3.1.5 and 4.3.1.10).  Cocones over a boundary are filled in
the base, moved to cones lying pointwise over the base of their apexes by pushing the diagram
along the base cocone, filled there, and moved back.

## Main results

* `LanglandsSpectral.isColimitCocone_comp_fibreInclusion`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace LanglandsSpectral

/-- The maximum of two coordinates on the square. -/
def maxSquare : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] :=
  mapOfPair ⟨fun x => max x.1 x.2, fun _ _ h => max_le_max h.1 h.2⟩

/-- At the first end `0` the maximum is the second coordinate. -/
theorem maxSquare_app_zero_left (d : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj d) :
    maxSquare.app d (endSimplex d 0, t) = t :=
  SSet.stdSimplex.ext _ _ fun _ => max_eq_right (Fin.zero_le _)

/-- At the second end `0` the maximum is the first coordinate. -/
theorem maxSquare_app_zero_right (d : SimplexCategoryᵒᵖ) (r : (Δ[1] : SSet.{u}).obj d) :
    maxSquare.app d (r, endSimplex d 0) = r :=
  SSet.stdSimplex.ext _ _ fun _ => max_eq_left (Fin.zero_le _)

/-- At the first end `1` the maximum is `1`. -/
theorem maxSquare_app_one_left (d : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj d) :
    maxSquare.app d (endSimplex d 1, t) = endSimplex d 1 :=
  SSet.stdSimplex.ext _ _ fun _ => max_eq_left (Fin.le_last _)

/-- At the second end `1` the maximum is `1`. -/
theorem maxSquare_app_one_right (d : SimplexCategoryᵒᵖ) (r : (Δ[1] : SSet.{u}).obj d) :
    maxSquare.app d (r, endSimplex d 1) = endSimplex d 1 :=
  SSet.stdSimplex.ext _ _ fun _ => max_eq_right (Fin.le_last _)

variable {X S L : SSet.{u}} {p : X ⟶ S}

/-- **A colimit cocone in a fibre is a colimit cocone in the total space** when the transports
keep such cocones and the vertex of the base is the colimit of the constant diagram. -/
theorem isColimitCocone_comp_fibreInclusion [Quasicategory S] (hp : IsCoCartesianFibration p)
    {s : S _⦋0⦌}
    (hpres : ∀ {a b : S _⦋0⦌} (f : Edge a b), ∃ F, IsAssociatedFunctor p f F ∧
      PreservesColimitsOfShape L F)
    (hbase : IsColimitCocone (const s : L ⊗ Δ[1] ⟶ S) s)
    {c : L ⊗ Δ[1] ⟶ (fibre p s : SSet.{u})} {x : (fibre p s : SSet.{u}) _⦋0⦌}
    (hc : IsColimitCocone c x) :
    IsColimitCocone (c ≫ (fibre p s).ι) x.1 := by
  have := hp.1
  obtain ⟨hx₁, -⟩ := id hc
  let h : L ⊗ Δ[1] ⟶ X := c ≫ (fibre p s).ι
  have hx : ι₁ ≫ h = const x.1 := by
    rw [← Category.assoc, hx₁, const_comp]
    rfl
  have hhp : h ≫ p = const s := by rw [Category.assoc, fibre_ι_comp, comp_const]
  let d : L ⟶ X := ι₀ ≫ h
  refine (isColimitCocone_iff_isStronglyInitial_coconeVertexOf (p := d) h x.1 rfl hx).2
    fun n σ hσ => ?_
  obtain ⟨G, v, hG₀, hG₁, rfl⟩ := altSlice.exists_lift_eq σ
  let Y : SSet.{u} := (∂Δ[n + 1] : SSet.{u})
  let b₀ : Y _⦋0⦌ := boundaryVertex n 0
  have hsym : SSet.yonedaEquiv.symm b₀ = (const b₀ : Δ[0] ⟶ Y) :=
    SSet.yonedaEquiv.injective
      ((Equiv.apply_symm_apply _ _).trans (SSet.yonedaEquiv_const b₀).symm)
  have hcone : lift (𝟙 L) (const b₀) ▷ Δ[1] ≫ G = h := by
    have e : ((L ◁ SSet.yonedaEquiv.symm b₀) ▷ Δ[1]) ≫ G = (fst L Δ[0] ▷ Δ[1]) ≫ h :=
      congrArg (fun t : (altSlice d) _⦋0⦌ => t.1.1) hσ
    have e' := lift (𝟙 L) (const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1] ≫= e
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, lift_whiskerLeft, lift_fst,
      id_whiskerRight, Category.id_comp, hsym, comp_const] at e'
    exact e'
  have hvx : (const b₀ : Δ[0] ⟶ Y) ≫ v = const x.1 := by
    rw [← hsym]
    exact congrArg (fun t : (altSlice d) _⦋0⦌ => t.1.2) hσ
  have hv0 : v.app _ b₀ = x.1 := by
    have e := congrArg SSet.yonedaEquiv hvx
    rwa [const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e
  -- filled in the base
  obtain ⟨U, w, hUG, hwv, hU₀, hU₁⟩ := exists_cone_extension (const s : L ⊗ Δ[n + 1] ⟶ S)
    (G ≫ p) (v ≫ p)
    (by rw [← Category.assoc, hG₀, Category.assoc, Category.assoc, hhp, comp_const, comp_const,
      comp_const])
    (by rw [← Category.assoc, hG₁, Category.assoc])
    (by
      rw [← Category.assoc, hcone, hhp, NatTrans.comp_app_apply, hv0,
        (vertex_mem_fibre_iff p s x.1).1 x.2]
      exact hbase)
  have hUG' : ∀ m l (y : Y.obj m) t,
      U.app m ((l, y.1), t) = p.app m (G.app m ((l, y), t)) := fun m l y t =>
    congrArg (fun φ : (L ⊗ Y) ⊗ Δ[1] ⟶ S => φ.app m ((l, y), t)) hUG
  have hU₁' : ∀ m l y, U.app m ((l, y), endSimplex m 1) = w.app m y := fun m l y =>
    congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ S => φ.app m (l, y)) hU₁
  -- the diagram pushed along the base cocone
  let R : Δ[1] ⊗ ((L ⊗ Δ[n + 1]) ⊗ Δ[1]) ⟶ S :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ maxSquare) ≫ U
  have hR₀ : ∀ m y t, R.app m (endSimplex m 0, (y, t)) = U.app m (y, t) := fun m y t =>
    congrArg (fun z => U.app m (y, z)) (maxSquare_app_zero_left m t)
  have hR₁ : ∀ m l y t, R.app m (endSimplex m 1, ((l, y), t)) = w.app m y := fun m l y t =>
    (congrArg (fun z => U.app m ((l, y), z)) (maxSquare_app_one_left m t)).trans (hU₁' m l y)
  have hRt₀ : ∀ m r y, R.app m (r, (y, endSimplex m 0)) = U.app m (y, r) := fun m r y =>
    congrArg (fun z => U.app m (y, z)) (maxSquare_app_zero_right m r)
  have hRt₁ : ∀ m r l y, R.app m (r, ((l, y), endSimplex m 1)) = w.app m y := fun m r l y =>
    (congrArg (fun z => U.app m ((l, y), z)) (maxSquare_app_one_right m r)).trans (hU₁' m l y)
  obtain ⟨aT, haTp, haT₀, haTedge⟩ := hp.exists_transport_homotopy (fst L Δ[n + 1] ≫ d)
    (lift (snd _ _) (fst _ _) ≫ U) (by
      rw [Category.assoc, Category.assoc, hhp, comp_const, comp_const, ← hU₀]
      rfl)
  have haTp' : ∀ m r y, p.app m (aT.app m (r, y)) = U.app m (y, r) := fun m r y =>
    congrArg (fun φ : Δ[1] ⊗ (L ⊗ Δ[n + 1]) ⟶ S => φ.app m (r, y)) haTp
  have haT₀' : ∀ m l y, aT.app m (endSimplex m 0, (l, y)) = d.app m l := fun m l y =>
    congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ X => φ.app m (l, y)) haT₀
  let S₀ : (L ⊗ Y : SSet.{u}).Subcomplex := ⊥
  obtain ⟨g, hg₀, hg₁, -⟩ := exists_homotopyOnEnds S₀ (Δ[1] ◁ (S₀.ι ▷ Δ[1]) ≫ snd _ _ ≫ G)
    (Δ[1] ◁ (L ◁ ∂Δ[n + 1].ι) ≫ aT) (snd _ _ ≫ snd L Y ≫ v)
    (fun m _ b => b.2.elim) (fun m _ b => b.2.elim)
  have hcases : ∀ {m} (y : (cylinderRim S₀ : SSet.{u}).obj m),
      ∃ (b : (L ⊗ Y).obj m) (i : Fin 2),
          y = ⟨(b, endSimplex m i), end_mem_cylinderRim S₀ m b i⟩ := fun {m} y => by
    rcases (Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2 with h | h
    · obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
      exact ⟨y.1.1, i, Subtype.ext (Prod.ext rfl hi)⟩
    · exact h.elim
  have hGv : ∀ m l (y : Y.obj m), G.app m ((l, y), endSimplex m 1) = v.app m y := fun m l y =>
    congrArg (fun φ : L ⊗ Y ⟶ X => φ.app m (l, y)) hG₁
  have hGd : ∀ m l (y : Y.obj m), G.app m ((l, y), endSimplex m 0) = d.app m l := fun m l y =>
    congrArg (fun φ : L ⊗ Y ⟶ X => φ.app m (l, y)) hG₀
  have hvp : ∀ m (y : Y.obj m), p.app m (v.app m y) = w.app m y.1 := fun m y =>
    (congrArg (fun φ : Y ⟶ S => φ.app m y) hwv).symm
  obtain ⟨GT, hGTp, hGTg, hGT₀, hGTedge⟩ := hp.exists_transport_of_mono (cylinderRim S₀).ι G
    (Δ[1] ◁ ((L ◁ ∂Δ[n + 1].ι) ▷ Δ[1]) ≫ R) g
    (by
      ext m ⟨⟨l, y⟩, t⟩
      exact (hR₀ m (l, y.1) t).trans (hUG' m l y t))
    (by
      ext m ⟨r, y⟩
      obtain ⟨⟨l, q⟩, i, rfl⟩ := hcases y
      fin_cases i
      · exact (congrArg (p.app m) (hg₀ m r _)).trans
          ((haTp' m r (l, q.1)).trans (hRt₀ m r (l, q.1)).symm)
      · exact (congrArg (p.app m) (hg₁ m r _)).trans ((hvp m q).trans (hRt₁ m r l q.1).symm))
    (by
      ext m y
      obtain ⟨⟨l, q⟩, i, rfl⟩ := hcases y
      fin_cases i
      · exact (hg₀ m _ _).trans ((haT₀' m l q.1).trans (hGd m l q).symm)
      · exact (hg₁ m _ _).trans (hGv m l q).symm)
    (fun k => by
      obtain ⟨⟨l, q⟩, i, rfl⟩ := hcases k
      fin_cases i
      · convert haTedge (l, q.1) using 2
        ext m t
        refine Eq.trans (congrArg (fun z => g.app m (t, z)) ?_)
          (hg₀ m t ((const ((l, q) : (L ⊗ Y) _⦋0⦌) : Δ[1] ⟶ L ⊗ Y).app m t))
        exact Subtype.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl))
      · refine isCoCartesianEdge_of_invStruct p
          ⟨(Edge.InvStruct.invStructId (v.app _ q)).ofEq ?_⟩
        rw [Edge.id_edge]
        refine Eq.trans ?_ ((hg₁ (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
          ((L ⊗ Y : SSet.{u}).σ 0 (l, q))).symm.trans
            (congrArg (fun z => g.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), z)) ?_))
        · exact (NatTrans.naturality_apply v _ _).symm
        · exact Subtype.ext (Prod.ext (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (L ⊗ Y).map φ.op (l, q))
            (SimplexCategory.eq_const_to_zero (SimplexCategory.σ 0)))
              (SSet.stdSimplex.ext _ _ fun _ => rfl)))
  have hGTp' : ∀ m r l (y : Y.obj m) t,
      p.app m (GT.app m (r, ((l, y), t))) = R.app m (r, ((l, y.1), t)) := fun m r l y t =>
    congrArg (fun φ : Δ[1] ⊗ ((L ⊗ Y) ⊗ Δ[1]) ⟶ S => φ.app m (r, ((l, y), t))) hGTp
  have hGTg' : ∀ m r (y : (cylinderRim S₀ : SSet.{u}).obj m),
      GT.app m (r, y.1) = g.app m (r, y) := fun m r y =>
    congrArg (fun φ : Δ[1] ⊗ (cylinderRim S₀ : SSet.{u}) ⟶ X => φ.app m (r, y)) hGTg
  have hGT₀' : ∀ m l (y : Y.obj m) t,
      GT.app m (endSimplex m 0, ((l, y), t)) = G.app m ((l, y), t) := fun m l y t =>
    congrArg (fun φ : (L ⊗ Y) ⊗ Δ[1] ⟶ X => φ.app m ((l, y), t)) hGT₀
  have hGTaT : ∀ m r l (y : Y.obj m),
      GT.app m (r, ((l, y), endSimplex m 0)) = aT.app m (r, (l, y.1)) := fun m r l y =>
    (hGTg' m r ⟨_, end_mem_cylinderRim S₀ m (l, y) 0⟩).trans (hg₀ m r _)
  have hGTv : ∀ m r l (y : Y.obj m),
      GT.app m (r, ((l, y), endSimplex m 1)) = v.app m y := fun m r l y =>
    (hGTg' m r ⟨_, end_mem_cylinderRim S₀ m (l, y) 1⟩).trans (hg₁ m r _)
  -- the first cone moved
  obtain ⟨path, hpcone, hpapex⟩ := relativeCones.exists_hom (p := p) (L := L) (T := Δ[1])
    (lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _ ≫ lift (𝟙 L) (const b₀)) (snd _ _)) ≫ GT)
    (const x.1)
    (by
      rw [comp_const]
      ext m ⟨l, r⟩
      refine (hGTv m r l _).trans ?_
      rw [← hv0]
      exact NatTrans.naturality_apply v _ _)
    (by
      rw [const_comp, (vertex_mem_fibre_iff p s x.1).1 x.2, comp_const, comp_const]
      ext m ⟨⟨l, r⟩, t⟩
      refine (hGTp' m r l _ t).trans ((hUG' m l _ _).trans ?_)
      have e : (lift (𝟙 L) (const b₀) ▷ Δ[1] ≫ G) ≫ p = const s := by rw [hcone, hhp]
      exact congrArg (fun φ : L ⊗ Δ[1] ⟶ S => φ.app m (l, maxSquare.app m (r, t))) e)
  have hpath : relativeCones.IsCoCartesianPath path := by
    refine ⟨?_, fun y => ?_⟩
    · rw [hpapex]
      refine isCoCartesianEdge_of_invStruct p ⟨(Edge.InvStruct.invStructId x.1).ofEq ?_⟩
      rw [Edge.id_edge]
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => X.map φ.op x.1)
        (SimplexCategory.eq_const_to_zero (SimplexCategory.σ 0))
    · convert hGTedge ((y.1, b₀), y.2) using 2
      ext m t
      exact congrArg (fun φ : (L ⊗ Δ[1]) ⊗ Δ[1] ⟶ X => φ.app m
        (((L.map (SimplexCategory.const m.unop ⦋0⦌ 0).op) y.1, t),
          (Δ[1] : SSet.{u}).map (SimplexCategory.const m.unop ⦋0⦌ 0).op y.2)) hpcone
  have hpath₀ : relativeCones.IsColimitInFibre
      (path.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
    intro s' c' x' hc' hx'
    have hx'' : x'.1 = x.1 := by
      rw [hx']
      exact (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ X =>
        φ.app _ (stdSimplex.obj₀Equiv.symm 0)) hpapex).trans (SSet.const_app_vertex _ _)
    obtain rfl : s = s' := by
      rw [← (vertex_mem_fibre_iff p s x.1).1 x.2, ← hx'']
      exact (vertex_mem_fibre_iff p s' x'.1).1 x'.2
    obtain rfl : x = x' := Subtype.ext hx''.symm
    obtain rfl : c = c' := (cancel_mono (fibre p s).ι).1 (by
      rw [hc', relativeCones.coneAt_app, hpcone]
      ext m ⟨l, t⟩
      refine Eq.trans ?_ (hGT₀' m l ((const b₀ : L ⟶ Y).app m l) t).symm
      exact (congrArg (fun φ : L ⊗ Δ[1] ⟶ X => φ.app m (l, t)) hcone).symm)
    exact hc
  have hz := relativeCones.isColimitInFibre_of_isCoCartesianPath hp hpres path hpath hpath₀
  have hinit := relativeCones.isInitialOver_toDiagrams hp _ fun c' h₀ hc' =>
    relativeCones.isColimitInFibre_of_isCoCartesianPath hp hpres c' hc' (h₀.symm ▸ hz)
  -- filled over the pushed diagram
  let one (K : SSet.{u}) : K ⟶ Δ[1] ⊗ K := lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K)
  obtain ⟨σ', hσ'G, hσ'v⟩ := relativeCones.exists_hom (p := p) (L := L)
    (one ((L ⊗ Y) ⊗ Δ[1]) ≫ GT) v
    (by ext m ⟨l, y⟩; exact hGTv m _ l y)
    (by
      ext m ⟨⟨l, y⟩, t⟩
      exact (hGTp' m _ l y t).trans ((hR₁ m l y.1 t).trans (hvp m y).symm))
  obtain ⟨τ', hτ'a, hτ'w⟩ := relativeDiagrams.exists_hom (p := p) (L := L)
    (one (L ⊗ Δ[n + 1]) ≫ aT) w (by
      ext m ⟨l, y⟩
      exact (haTp' m _ (l, y)).trans (hU₁' m l y))
  obtain ⟨F', hF', hF'τ⟩ := hinit n σ' τ' (relativeDiagrams.hom_ext
      (by
        rw [relativeCones.diagram_comp_toDiagrams, hσ'G, relativeDiagrams.diagram_natural, hτ'a]
        ext m ⟨l, y⟩
        exact hGTaT m _ l y)
      (by
        rw [relativeCones.base_comp_toDiagrams, hσ'v]
        refine hwv.symm.trans ((congrArg (∂Δ[n + 1].ι ≫ ·) hτ'w.symm).trans ?_)
        exact (Category.assoc _ _ _).symm))
    (by
      have e : (const b₀ : Δ[0] ⟶ Y) ≫ σ' =
          (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ path := by
        refine relativeCones.hom_ext ?_ ?_
        · rw [relativeCones.cone_natural, relativeCones.cone_natural, hσ'G, hpcone]
          ext m ⟨⟨l, q⟩, t⟩
          rfl
        · rw [relativeCones.apex, relativeCones.apex, Category.assoc, Category.assoc]
          change (const b₀ : Δ[0] ⟶ Y) ≫ relativeCones.apex σ' =
            (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ relativeCones.apex path
          rw [hσ'v, hpapex, hvx, comp_const]
      have e' := congrArg SSet.yonedaEquiv e
      rwa [const_comp, const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e')
  let F : (L ⊗ Δ[n + 1]) ⊗ Δ[1] ⟶ X := relativeCones.cone F'
  let e : Δ[n + 1] ⟶ X := relativeCones.apex F'
  have hFG : ((L ◁ ∂Δ[n + 1].ι) ▷ Δ[1]) ≫ F = one ((L ⊗ Y) ⊗ Δ[1]) ≫ GT := by
    rw [← relativeCones.cone_natural, hF', hσ'G]
  have hev : ∂Δ[n + 1].ι ≫ e = v := by
    rw [← hσ'v, ← hF']
    exact (Category.assoc _ _ _).symm
  have hFa : ι₀ ≫ F = one (L ⊗ Δ[n + 1]) ≫ aT := by
    rw [← relativeCones.diagram_comp_toDiagrams, hF'τ, hτ'a]
  have hFe : ι₁ ≫ F = snd L Δ[n + 1] ≫ e := relativeCones.ι₁_cone F'
  have hew : e ≫ p = w := by
    rw [← relativeCones.base_comp_toDiagrams, hF'τ, hτ'w]
  -- moved back
  let T : (L ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[n + 1] : Subcomplex.{u} _).preimage (snd L Δ[n + 1])
  let ε : (T : SSet.{u}) ⟶ L ⊗ Y := lift (T.ι ≫ fst _ _)
    (Subcomplex.lift (T.ι ≫ snd _ _) (by
      rintro m _ ⟨q, rfl⟩
      exact q.2))
  have hev' : ∀ m (y : Y.obj m), e.app m y.1 = v.app m y := fun m y =>
    congrArg (fun φ : Y ⟶ X => φ.app m y) hev
  obtain ⟨k, hk₀, hk₁, hkT⟩ := exists_homotopyOnEnds T (Δ[1] ◁ (ε ▷ Δ[1]) ≫ GT) aT
    (snd _ _ ≫ snd L Δ[n + 1] ≫ e)
    (fun m r b => hGTaT m r _ _)
    (fun m r b => (hGTv m r _ _).trans (hev' m ⟨b.1.2, b.2⟩).symm)
  have hcasesT : ∀ {m} (y : (cylinderRim T : SSet.{u}).obj m),
      (∃ (b : (L ⊗ Δ[n + 1] : SSet.{u}).obj m) (i : Fin 2),
          y = ⟨(b, endSimplex m i), end_mem_cylinderRim T m b i⟩) ∨
        ∃ (b : (T : SSet.{u}).obj m) (r : (Δ[1] : SSet.{u}).obj m),
          y = ⟨(b.1, r), mem_cylinderRim T b.2 r⟩ := fun {m} y => by
    rcases (Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2 with h | h
    · obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
      exact Or.inl ⟨y.1.1, i, Subtype.ext (Prod.ext rfl hi)⟩
    · exact Or.inr ⟨⟨y.1.1, h⟩, y.1.2, rfl⟩
  obtain ⟨Ψ, hΨk, -, -⟩ := exists_lift_homotopy_one (p := p) (cylinderRim T)
    (mem_cylinderRim_zero T) k F R
    (by
      ext m y
      rcases hcasesT y with ⟨⟨l, q⟩, i, rfl⟩ | ⟨⟨⟨l, q⟩, hq⟩, r, rfl⟩
      · fin_cases i
        · exact (hk₀ m _ _).trans
            (congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ X => φ.app m (l, q)) hFa).symm
        · exact (hk₁ m _ _).trans
            (congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ X => φ.app m (l, q)) hFe).symm
      · exact (hkT m _ _ r).trans
          (congrArg (fun φ : (L ⊗ Y) ⊗ Δ[1] ⟶ X => φ.app m ((l, ⟨q, hq⟩), r)) hFG).symm)
    (by
      ext m ⟨t, y⟩
      rcases hcasesT y with ⟨⟨l, q⟩, i, rfl⟩ | ⟨⟨⟨l, q⟩, hq⟩, r, rfl⟩
      · fin_cases i
        · exact (congrArg (p.app m) (hk₀ m t _)).trans
            ((haTp' m t (l, q)).trans (hRt₀ m t (l, q)).symm)
        · exact (congrArg (p.app m) (hk₁ m t _)).trans
            ((congrArg (fun φ : Δ[n + 1] ⟶ S => φ.app m q) hew).trans (hRt₁ m t l q).symm)
      · exact (congrArg (p.app m) (hkT m t _ r)).trans (hGTp' m t l ⟨q, hq⟩ r))
    (by
      ext m ⟨⟨l, q⟩, r⟩
      exact (congrArg (fun φ : (L ⊗ Δ[n + 1]) ⊗ Δ[1] ⟶ S => φ.app m ((l, q), r))
        (relativeCones.cone_comp F')).trans
          ((congrArg (fun φ : Δ[n + 1] ⟶ S => φ.app m q) hew).trans (hR₁ m l q r).symm))
    (fun m b _ hb => by
      obtain ⟨-, hone, -⟩ := ends_of_not_mem_cylinderRim hb
      refine ⟨(Edge.InvStruct.invStructId (e.app _ ((Δ[n + 1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b.1.2))).ofEq ?_⟩
      rw [Edge.id_edge]
      change X.σ 0 _ = k.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), _)
      refine Eq.trans ?_ (Eq.trans (hk₁ (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
        ((L ⊗ Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          ((L ⊗ Δ[n + 1] : SSet.{u}).map
            (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b.1))).symm
        (congrArg (fun z => k.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), z)) ?_))
      · exact (NatTrans.naturality_apply e _ _).symm
      · exact Subtype.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => hone.symm)))
  have hΨ : ∀ m r (y : (cylinderRim T : SSet.{u}).obj m),
      Ψ.app m (r, y.1) = k.app m (r, y) := fun m r y =>
    congrArg (fun φ : Δ[1] ⊗ (cylinderRim T : SSet.{u}) ⟶ X => φ.app m (r, y)) hΨk
  let zero (K : SSet.{u}) : K ⟶ Δ[1] ⊗ K := lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)
  refine ⟨altSlice.lift (zero ((L ⊗ Δ[n + 1]) ⊗ Δ[1]) ≫ Ψ) e
    (by
      ext m ⟨l, q⟩
      exact (hΨ m _ ⟨_, end_mem_cylinderRim T m (l, q) 0⟩).trans
        ((hk₀ m _ _).trans (haT₀' m l q)))
    (by
      ext m ⟨l, q⟩
      exact (hΨ m _ ⟨_, end_mem_cylinderRim T m (l, q) 1⟩).trans (hk₁ m _ _)), ?_⟩
  rw [altSlice.comp_lift]
  congr 1
  ext m ⟨⟨l, q⟩, r⟩
  exact (hΨ m _ ⟨_, mem_cylinderRim T (b := (l, q.1)) q.2 r⟩).trans
    ((hkT m _ ⟨(l, q.1), q.2⟩ r).trans (hGT₀' m l q r))

end LanglandsSpectral

end
