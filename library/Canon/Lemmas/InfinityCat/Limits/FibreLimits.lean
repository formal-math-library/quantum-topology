import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.Limits.RelativeLimitCones
import Canon.Lemmas.InfinityCat.RelativeColimit

/-!
# A limit in a fibre of a coCartesian fibration is a limit relative to it

Let `p : X ⟶ S` be a coCartesian fibration over a quasicategory.  A cone in the fibre over a
vertex `s` that is final among the cones over its diagram in that fibre is final over the map to
diagrams: no condition on the pushforward functors is needed, unlike for colimits (Lurie, *Higher
topos theory*, Proposition 4.3.1.10, dualised).  The apexes of a boundary of cones are pushed
forward to the fibre over the last vertex, the diagrams are contracted to the last one, the cones
follow along the coCartesian edges at their apexes, are filled there, and are pulled back.

## Main definitions and results

* `InfinityCat.IsFinalCone`: a cone is final among the cones over its diagram.
* `InfinityCat.relativeLimitCones.isFinalOver_toDiagrams`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The cone `h` with apex `x` is *final among the cones over its diagram*: every boundary of such
cones whose last cone is `h` has a filler. -/
def IsFinalCone {L C : SSet.{u}} (h : L ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌) : Prop :=
  ∀ (n : ℕ) (G : (L ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] ⟶ C) (e : (∂Δ[n + 1] : SSet.{u}) ⟶ C),
    ι₀ ≫ G = snd _ _ ≫ e → ι₁ ≫ G = fst _ _ ≫ ι₁ ≫ h →
    lift (𝟙 L) (const (boundaryVertex n (Fin.last (n + 1)))) ▷ Δ[1] ≫ G = h →
    e.app _ (boundaryVertex n (Fin.last (n + 1))) = x →
      ∃ (F : (L ⊗ Δ[n + 1]) ⊗ Δ[1] ⟶ C) (w : Δ[n + 1] ⟶ C),
        (L ◁ ∂Δ[n + 1].ι) ▷ Δ[1] ≫ F = G ∧ ∂Δ[n + 1].ι ≫ w = e ∧
          ι₀ ≫ F = snd _ _ ≫ w ∧ ι₁ ≫ F = fst _ _ ≫ ι₁ ≫ h

/-- A simplex at the last vertex, in the boundary. -/
theorem eq_const_boundaryVertex_last {n : ℕ} {d : SimplexCategoryᵒᵖ}
    {y : (∂Δ[n + 1] : SSet.{u}).obj d}
    (hy : y ∈ (Subcomplex.ofSimplex (boundaryVertex.{u} n (Fin.last (n + 1)))).obj d) :
    y = (const (boundaryVertex.{u} n (Fin.last (n + 1))) :
      (∂Δ[n + 1] : SSet.{u}) ⟶ _).app d y := by
  obtain ⟨f, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hy
  exact congrArg (fun φ : d.unop ⟶ ⦋0⦌ =>
    (∂Δ[n + 1] : SSet.{u}).map φ.op (boundaryVertex n (Fin.last (n + 1))))
    (SimplexCategory.eq_const_to_zero f)

namespace relativeLimitCones

variable {X S L : SSet.{u}} {p : X ⟶ S}

/-- The cone of the vertex `z` is final in the fibre that contains it. -/
def IsLimitInFibre (z : (relativeLimitCones p L) _⦋0⦌) : Prop :=
  ∀ (s : S _⦋0⦌) (h : L ⊗ Δ[1] ⟶ (fibre p s : SSet.{u})) (x : (fibre p s : SSet.{u}) _⦋0⦌),
    h ≫ (fibre p s).ι = coneAt z → x.1 = apexAt z → IsFinalCone h x

/-- A family of cones, moved to the fibre over the last vertex of its simplex: the apexes along
coCartesian edges, the diagrams along the contraction to the last one, constantly at the last
cone. -/
theorem exists_transport_to_last (hp : IsCoCartesianFibration p) [Quasicategory S] {n : ℕ}
    (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ relativeLimitCones p L)
    (τ : Δ[n + 1] ⟶ relativeDiagrams p L) (hστ : σ ≫ toDiagrams p L = ∂Δ[n + 1].ι ≫ τ) :
    let v := relativeDiagrams.base τ
    let R := contractToLast (n + 1) ≫ v
    let θ : Δ[1] ⊗ (L ⊗ Δ[n + 1]) ⟶ X :=
      lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ contractToLast (n + 1)) ≫
        relativeDiagrams.diagram τ
    let b := boundaryVertex.{u} n (Fin.last (n + 1))
    ∃ (eT : Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ X)
      (GT : Δ[1] ⊗ ((L ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1]) ⟶ X),
      eT ≫ p = Δ[1] ◁ ∂Δ[n + 1].ι ≫ R ∧
        lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ eT = apex σ ∧
        (∀ d r y, y ∈ (Subcomplex.ofSimplex b).obj d → eT.app d (r, y) = (apex σ).app d y) ∧
        (∀ d r l y t, p.app d (GT.app d (r, ((l, y), t))) = R.app d (r, y.1)) ∧
        (∀ d l y t, GT.app d (endSimplex d 0, ((l, y), t)) = (cone σ).app d ((l, y), t)) ∧
        (∀ d r l y, GT.app d (r, ((l, y), endSimplex d 0)) = eT.app d (r, y)) ∧
        (∀ d r l y, GT.app d (r, ((l, y), endSimplex d 1)) = θ.app d (r, (l, y.1))) ∧
        ∀ d r l y t, y ∈ (Subcomplex.ofSimplex b).obj d →
          GT.app d (r, ((l, y), t)) = (cone σ).app d ((l, y), t) := by
  intro v R θ b
  have := hp.1
  let Y : SSet.{u} := (∂Δ[n + 1] : SSet.{u})
  let G : (L ⊗ Y) ⊗ Δ[1] ⟶ X := cone σ
  let e : Y ⟶ X := apex σ
  let a : L ⊗ Δ[n + 1] ⟶ X := relativeDiagrams.diagram τ
  have hev : e ≫ p = ∂Δ[n + 1].ι ≫ v := by
    rw [← base_comp_toDiagrams, hστ, relativeDiagrams.base, Category.assoc]
  have hG₁ : ι₁ ≫ G = L ◁ ∂Δ[n + 1].ι ≫ a := by
    rw [← diagram_comp_toDiagrams, hστ, relativeDiagrams.diagram_natural]
  have hG₀' : ∀ d l (y : Y.obj d), G.app d ((l, y), endSimplex d 0) = e.app d y := fun d l y =>
    congrArg (fun φ : L ⊗ Y ⟶ X => φ.app d (l, y)) (ι₀_cone σ)
  have hG₁' : ∀ d l (y : Y.obj d), G.app d ((l, y), endSimplex d 1) = a.app d (l, y.1) :=
    fun d l y => congrArg (fun φ : L ⊗ Y ⟶ X => φ.app d (l, y)) hG₁
  have hev' : ∀ d (y : Y.obj d), p.app d (e.app d y) = v.app d y.1 := fun d y =>
    congrArg (fun φ : Y ⟶ S => φ.app d y) hev
  have hθp : ∀ d r l y, p.app d (θ.app d (r, (l, y))) = R.app d (r, y) := fun d r l y =>
    congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ S =>
      φ.app d (l, (contractToLast (n + 1)).app d (r, y))) (relativeDiagrams.diagram_comp τ)
  have hR₀ : ∀ d y, R.app d (endSimplex d 0, y) = v.app d y := fun d y =>
    congrArg (v.app d) (contractToLast_app_zero (n + 1) d y)
  have hθ₀ : ∀ d l y, θ.app d (endSimplex d 0, (l, y)) = a.app d (l, y) := fun d l y =>
    congrArg (fun q => a.app d (l, q)) (contractToLast_app_zero (n + 1) d y)
  have hlast := fun d r (y : (Δ[n + 1] : SSet.{u}).obj d) hy =>
    (contractToLast_app_last (n + 1) d y hy r).trans (stdSimplex.ext _ _ fun i => (hy i).symm)
  have hblast : ∀ d (y : Y.obj d), y ∈ (Subcomplex.ofSimplex b).obj d →
      ∀ i, stdSimplex.asOrderHom y.1 i = Fin.last (n + 1) := fun d y hy i => by
    rw [eq_const_boundaryVertex_last hy]
    rfl
  have hbconst : ∀ d (q : (Δ[0] : SSet.{u}).obj d), (const b : (Δ[0] : SSet.{u}) ⟶ Y).app d q ∈
      (Subcomplex.ofSimplex b).obj d := fun d q =>
    (Subcomplex.mem_ofSimplex_obj_iff b _).2 ⟨_, rfl⟩
  have : Mono (const b : (Δ[0] : SSet.{u}) ⟶ Y) :=
    (NatTrans.mono_iff_mono_app _).2 fun _ => (mono_iff_injective _).2 fun q q' _ =>
      stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨eT, heTp, heTb, heT₀, heTedge⟩ := hp.exists_transport_of_mono
    (const b : (Δ[0] : SSet.{u}) ⟶ Y) e (Δ[1] ◁ ∂Δ[n + 1].ι ≫ R)
    (snd _ _ ≫ (const b : (Δ[0] : SSet.{u}) ⟶ Y) ≫ e)
    (by ext d y; exact (hR₀ d y.1).trans (hev' d y).symm)
    (by
      ext d ⟨r, q⟩
      refine (hev' d _).trans ?_
      exact (congrArg (v.app d) (hlast d r _ (hblast d _ (hbconst d q)))).symm)
    (by ext d q; rfl)
    (fun k => isCoCartesianEdge_of_invStruct p ⟨(Edge.InvStruct.invStructId
      (e.app _ b)).ofEq (NatTrans.naturality_apply e (SimplexCategory.σ 0).op b).symm⟩)
  have heTp' : ∀ d r (y : Y.obj d), p.app d (eT.app d (r, y)) = R.app d (r, y.1) := fun d r y =>
    congrArg (fun φ : Δ[1] ⊗ Y ⟶ S => φ.app d (r, y)) heTp
  have heT₀' : ∀ d (y : Y.obj d), eT.app d (endSimplex d 0, y) = e.app d y := fun d y =>
    congrArg (fun φ : Y ⟶ X => φ.app d y) heT₀
  have heTb' : ∀ d r (y : Y.obj d), y ∈ (Subcomplex.ofSimplex b).obj d →
      eT.app d (r, y) = e.app d y := fun d r y hy => by
    have h := congrArg (fun φ : Δ[1] ⊗ (Δ[0] : SSet.{u}) ⟶ X => φ.app d (r,
      (const (stdSimplex.obj₀Equiv.symm 0) : Y ⟶ Δ[0]).app d y)) heTb
    rw [eq_const_boundaryVertex_last hy]
    exact h
  -- the cones follow, constant at the last one
  let S₀ : (L ⊗ Y : SSet.{u}).Subcomplex := (Subcomplex.ofSimplex b).preimage (snd L Y)
  obtain ⟨g, hg₀, hg₁, hgS⟩ := exists_homotopyOnEnds S₀ (snd _ _ ≫ (S₀.ι ▷ Δ[1]) ≫ G)
    (Δ[1] ◁ snd L Y ≫ eT) (Δ[1] ◁ (L ◁ ∂Δ[n + 1].ι) ≫ θ)
    (fun d r q => (hG₀' d q.1.1 q.1.2).trans (heTb' d r _ q.2).symm)
    (fun d r q => (hG₁' d q.1.1 q.1.2).trans
      (congrArg (fun w => a.app d (q.1.1, w)) (hlast d r _ (hblast d _ q.2))).symm)
  have hcases : ∀ {d} (y : (cylinderRim S₀ : SSet.{u}).obj d),
      (∃ (c : (L ⊗ Y).obj d) (i : Fin 2),
          y = ⟨(c, endSimplex d i), end_mem_cylinderRim S₀ d c i⟩) ∨
        ∃ (c : (S₀ : SSet.{u}).obj d) (r : (Δ[1] : SSet.{u}).obj d),
          y = ⟨(c.1, r), mem_cylinderRim S₀ c.2 r⟩ := fun {d} y => by
    rcases (Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2 with h | h
    · obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
      exact Or.inl ⟨y.1.1, i, Subtype.ext (Prod.ext rfl hi)⟩
    · exact Or.inr ⟨⟨y.1.1, h⟩, y.1.2, rfl⟩
  obtain ⟨GT, hGTg, hGT₀, hGTp⟩ := exists_lift_homotopy_zero (p := p) (cylinderRim S₀)
    (mem_cylinderRim_zero S₀) g G (Δ[1] ◁ (fst _ _ ≫ snd L Y ≫ ∂Δ[n + 1].ι) ≫ R)
    (by
      ext d y
      rcases hcases y with ⟨⟨l, q⟩, i, rfl⟩ | ⟨c, r, rfl⟩
      · fin_cases i
        · exact (hg₀ d _ _).trans ((heT₀' d q).trans (hG₀' d l q).symm)
        · exact (hg₁ d _ _).trans ((hθ₀ d l q.1).trans (hG₁' d l q).symm)
      · exact hgS d _ c r)
    (by
      ext d ⟨t, y⟩
      rcases hcases y with ⟨⟨l, q⟩, i, rfl⟩ | ⟨⟨⟨l, q⟩, hq⟩, r, rfl⟩
      · fin_cases i
        · exact (congrArg (p.app d) (hg₀ d t _)).trans (heTp' d t q)
        · exact (congrArg (p.app d) (hg₁ d t _)).trans (hθp d t l q.1)
      · refine (congrArg (p.app d) (hgS d t _ r)).trans ?_
        refine (congrArg (fun φ : (L ⊗ Y) ⊗ Δ[1] ⟶ S => φ.app d ((l, q), r)) (cone_comp σ)).trans ?_
        exact (hev' d q).trans (congrArg (v.app d) (hlast d t _ (hblast d q hq))).symm)
    (by
      ext d ⟨⟨l, q⟩, r⟩
      refine (congrArg (fun φ : (L ⊗ Y) ⊗ Δ[1] ⟶ S => φ.app d ((l, q), r)) (cone_comp σ)).trans ?_
      exact (hev' d q).trans (hR₀ d q.1).symm)
    (fun m c _ hc => by
      obtain ⟨hfirst, -, -⟩ := ends_of_not_mem_cylinderRim hc
      convert heTedge (Y.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op c.1.2) using 2
      ext d t
      refine Eq.trans ?_ (hg₀ d t ((const (X := (Δ[1] : SSet.{u}))
        ((L ⊗ Y : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op c.1)).app d t))
      exact congrArg (fun w => g.app d (t, w))
        (Subtype.ext (Prod.ext rfl (stdSimplex.ext _ _ fun _ => hfirst))))
  have hGT : ∀ d r (y : (cylinderRim S₀ : SSet.{u}).obj d), GT.app d (r, y.1) = g.app d (r, y) :=
    fun d r y => congrArg (fun φ : Δ[1] ⊗ (cylinderRim S₀ : SSet.{u}) ⟶ X => φ.app d (r, y)) hGTg
  have hGT₀' : ∀ d l (y : Y.obj d) t,
      GT.app d (endSimplex d 0, ((l, y), t)) = G.app d ((l, y), t) := fun d l y t =>
    congrArg (fun φ : (L ⊗ Y) ⊗ Δ[1] ⟶ X => φ.app d ((l, y), t)) hGT₀
  have hGTp' : ∀ d r l (y : Y.obj d) t, p.app d (GT.app d (r, ((l, y), t))) = R.app d (r, y.1) :=
    fun d r l y t =>
      congrArg (fun φ : Δ[1] ⊗ ((L ⊗ Y) ⊗ Δ[1]) ⟶ S => φ.app d (r, ((l, y), t))) hGTp
  have hGTe : ∀ d r l (y : Y.obj d),
      GT.app d (r, ((l, y), endSimplex d 0)) = eT.app d (r, y) := fun d r l y =>
    (hGT d r ⟨_, end_mem_cylinderRim S₀ d (l, y) 0⟩).trans (hg₀ d r _)
  have hGTθ : ∀ d r l (y : Y.obj d),
      GT.app d (r, ((l, y), endSimplex d 1)) = θ.app d (r, (l, y.1)) := fun d r l y =>
    (hGT d r ⟨_, end_mem_cylinderRim S₀ d (l, y) 1⟩).trans (hg₁ d r _)
  refine ⟨eT, GT, heTp, heT₀, heTb', hGTp', hGT₀', hGTe, hGTθ, fun d r l y t hy => ?_⟩
  exact (hGT d r ⟨_, mem_cylinderRim S₀ (b := (l, y)) hy t⟩).trans (hgS d r ⟨(l, y), hy⟩ t)

/-- **A limit in a fibre is final over its diagram** in a coCartesian fibration over a
quasicategory. -/
theorem isFinalOver_toDiagrams (hp : IsCoCartesianFibration p) [Quasicategory S]
    (z : (relativeLimitCones p L) _⦋0⦌) (hz : IsLimitInFibre z) :
    IsFinalOver (toDiagrams p L) z := by
  intro n σ τ hστ hσ₀
  have := hp.1
  let Y : SSet.{u} := (∂Δ[n + 1] : SSet.{u})
  let b : Y _⦋0⦌ := boundaryVertex n (Fin.last (n + 1))
  let e : Y ⟶ X := apex σ
  let a : L ⊗ Δ[n + 1] ⟶ X := relativeDiagrams.diagram τ
  let v : Δ[n + 1] ⟶ S := relativeDiagrams.base τ
  let s : S _⦋0⦌ := v.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)))
  -- the base and the diagrams, contracted to the last vertex
  let R : Δ[1] ⊗ Δ[n + 1] ⟶ S := contractToLast (n + 1) ≫ v
  let θ : Δ[1] ⊗ (L ⊗ Δ[n + 1]) ⟶ X :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ contractToLast (n + 1)) ≫ a
  have hR₀ : ∀ d y, R.app d (endSimplex d 0, y) = v.app d y := fun d y =>
    congrArg (v.app d) (contractToLast_app_zero (n + 1) d y)
  have hconst : ∀ d y, v.app d ((const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) :
      (Δ[n + 1] : SSet.{u}) ⟶ Δ[n + 1]).app d y) =
        (const s : (Δ[n + 1] : SSet.{u}) ⟶ S).app d y := fun d y =>
    NatTrans.naturality_apply v _ _
  have hR₁ : ∀ d y, R.app d (endSimplex d 1, y) =
      (const s : (Δ[n + 1] : SSet.{u}) ⟶ S).app d y := fun d y =>
    (congrArg (v.app d) (contractToLast_app_one (n + 1) d y)).trans (hconst d y)
  have hθp : ∀ d r l y, p.app d (θ.app d (r, (l, y))) = R.app d (r, y) := fun d r l y =>
    congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ S =>
      φ.app d (l, (contractToLast (n + 1)).app d (r, y))) (relativeDiagrams.diagram_comp τ)
  have hθ₀ : ∀ d l y, θ.app d (endSimplex d 0, (l, y)) = a.app d (l, y) := fun d l y =>
    congrArg (fun q => a.app d (l, q)) (contractToLast_app_zero (n + 1) d y)
  obtain ⟨eT, GT, heTp, heT₀, heTb', hGTp', hGT₀', hGTe, hGTθ, hGTb⟩ :=
    exists_transport_to_last hp σ τ hστ
  have heTp' : ∀ d r (y : Y.obj d), p.app d (eT.app d (r, y)) = R.app d (r, y.1) := fun d r y =>
    congrArg (fun φ : Δ[1] ⊗ Y ⟶ S => φ.app d (r, y)) heTp
  -- the fibre over the last vertex
  let one (T : SSet.{u}) : T ⟶ Δ[1] ⊗ T := lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 T)
  have he₁ : (one Y ≫ eT) ≫ p = const s := by
    ext d y
    exact (heTp' d _ y).trans (hR₁ d y.1)
  have hG₁p : (one ((L ⊗ Y) ⊗ Δ[1]) ≫ GT) ≫ p = const s := by
    ext d ⟨⟨l, y⟩, t⟩
    exact (hGTp' d _ l y t).trans (hR₁ d y.1)
  let e' : Y ⟶ (fibre p s : SSet.{u}) := Subcomplex.lift _ (range_le_fibre p s _ he₁)
  let G' : (L ⊗ Y) ⊗ Δ[1] ⟶ (fibre p s : SSet.{u}) :=
    Subcomplex.lift _ (range_le_fibre p s _ hG₁p)
  let h : L ⊗ Δ[1] ⟶ (fibre p s : SSet.{u}) := lift (𝟙 L) (const b) ▷ Δ[1] ≫ G'
  have hθ₁ : ∀ d l y, θ.app d (endSimplex d 1, (l, y)) = a.app d (l,
      (const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) :
        (Δ[n + 1] : SSet.{u}) ⟶ Δ[n + 1]).app d y) :=
    fun d l y => congrArg (fun w => a.app d (l, w)) (contractToLast_app_one (n + 1) d y)
  obtain ⟨F, w, hFG, hwe, hF₀, hF₁⟩ := hz s h (e'.app _ b)
    (by
      subst hσ₀
      rw [coneAt_app]
      ext d ⟨l, r⟩
      exact hGTb d _ l _ r ((Subcomplex.mem_ofSimplex_obj_iff b _).2 ⟨_, rfl⟩))
    (by
      subst hσ₀
      exact heTb' _ _ b (Subcomplex.mem_ofSimplex_obj b))
    n G' e'
    (by ext d ⟨l, y⟩; exact Subtype.ext (hGTe d _ l y))
    (by
      ext d ⟨l, y⟩
      refine Subtype.ext ((hGTθ d _ l y).trans ((hθ₁ d l y.1).trans ?_))
      exact ((hGTθ d _ l ((const b : L ⟶ Y).app d l)).trans (hθ₁ d l _)).symm)
    rfl rfl
  -- pulled back
  have hN : ∀ {m : ℕ} {y : (Δ[n + 1] : SSet.{u}) _⦋m⦌}, y ∉ (∂Δ[n + 1] : Subcomplex.{u} _).obj _ →
      stdSimplex.asOrderHom y (Fin.last m) = Fin.last (n + 1) := fun {m y} hy => by
    have hs : Function.Surjective (stdSimplex.asOrderHom y) := by
      by_contra h
      exact hy h
    obtain ⟨i, hi⟩ := hs (Fin.last _)
    exact le_antisymm (Fin.le_last _)
      (hi.ge.trans ((stdSimplex.asOrderHom y).monotone (Fin.le_last i)))
  have hinv : ∀ y : Y _⦋0⦌, y = b → Nonempty (Edge.mk' (SSet.yonedaEquiv
      (lift (𝟙 Δ[1]) (const y) ≫ eT))).InvStruct := fun y hy => by
    subst hy
    refine ⟨(Edge.InvStruct.invStructId (e.app _ b)).ofEq ?_⟩
    refine Eq.trans ?_ (heTb' (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      (Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op b)
      ((Subcomplex.mem_ofSimplex_obj_iff b _).2 ⟨_, rfl⟩)).symm
    refine (NatTrans.naturality_apply e (SimplexCategory.σ 0).op b).symm.trans ?_
    exact congrArg (fun f => e.app (op ⦋1⦌) (Y.map (Quiver.Hom.op f) b))
      (SimplexCategory.eq_const_to_zero (SimplexCategory.σ 0))
  obtain ⟨W, hWeT, hW₁, hWR⟩ := exists_lift_homotopy_one (p := p)
    (∂Δ[n + 1] : Subcomplex.{u} _) (fun c => by
      rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]; exact Set.mem_univ c)
    eT (w ≫ (fibre p s).ι) R
    (by ext d y; exact (congrArg (fun φ : Y ⟶ (fibre p s : SSet.{u}) => (φ.app d y).1) hwe).symm)
    heTp
    (by
      ext d y
      exact (congrArg (fun φ : (fibre p s : SSet.{u}) ⟶ S => φ.app d (w.app d y))
        (fibre_ι_comp p s)).trans (hR₁ d y).symm)
    (fun m c _ hc => hinv _ (Subtype.ext (stdSimplex.ext _ _ fun _ => hN hc)))
  let T : (L ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[n + 1] : Subcomplex.{u} _).preimage (snd L Δ[n + 1])
  let ε : (T : SSet.{u}) ⟶ L ⊗ Y := lift (T.ι ≫ fst _ _)
    (Subcomplex.lift (T.ι ≫ snd _ _) (by
      rintro d _ ⟨q, rfl⟩
      exact q.2))
  have hW : ∀ d r (y : Y.obj d), W.app d (r, y.1) = eT.app d (r, y) := fun d r y =>
    congrArg (fun φ : Δ[1] ⊗ Y ⟶ X => φ.app d (r, y)) hWeT
  obtain ⟨k, hk₀, hk₁, hkT⟩ := exists_homotopyOnEnds T (Δ[1] ◁ (ε ▷ Δ[1]) ≫ GT)
    (Δ[1] ◁ snd L Δ[n + 1] ≫ W) θ
    (fun d r c => (hGTe d r _ _).trans (hW d r ⟨c.1.2, c.2⟩).symm)
    (fun d r c => hGTθ d r _ _)
  have hcasesT : ∀ {d} (y : (cylinderRim T : SSet.{u}).obj d),
      (∃ (c : (L ⊗ Δ[n + 1] : SSet.{u}).obj d) (i : Fin 2),
          y = ⟨(c, endSimplex d i), end_mem_cylinderRim T d c i⟩) ∨
        ∃ (c : (T : SSet.{u}).obj d) (r : (Δ[1] : SSet.{u}).obj d),
          y = ⟨(c.1, r), mem_cylinderRim T c.2 r⟩ := fun {d} y => by
    rcases (Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2 with h | h
    · obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
      exact Or.inl ⟨y.1.1, i, Subtype.ext (Prod.ext rfl hi)⟩
    · exact Or.inr ⟨⟨y.1.1, h⟩, y.1.2, rfl⟩
  obtain ⟨Ψ, hΨk, hΨ₁, hΨR⟩ := exists_lift_homotopy_one (p := p) (cylinderRim T)
    (mem_cylinderRim_zero T) k (F ≫ (fibre p s).ι)
    (Δ[1] ◁ (fst _ _ ≫ snd L Δ[n + 1]) ≫ R)
    (by
      ext d y
      rcases hcasesT y with ⟨⟨l, q⟩, i, rfl⟩ | ⟨⟨⟨l, q⟩, hq⟩, r, rfl⟩
      · fin_cases i
        · exact (hk₀ d _ _).trans ((congrArg (fun φ : Δ[n + 1] ⟶ X => φ.app d q) hW₁).trans
            (congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ (fibre p s : SSet.{u}) => (φ.app d (l, q)).1)
              hF₀).symm)
        · refine (hk₁ d _ _).trans ((hθ₁ d l q).trans ?_)
          refine Eq.trans ?_ (congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ (fibre p s : SSet.{u}) =>
            (φ.app d (l, q)).1) hF₁).symm
          exact ((hGTθ d _ l ((const b : L ⟶ Y).app d l)).trans (hθ₁ d l _)).symm
      · exact (hkT d _ _ r).trans (congrArg (fun φ : (L ⊗ Y) ⊗ Δ[1] ⟶ (fibre p s : SSet.{u}) =>
          (φ.app d ((l, ⟨q, hq⟩), r)).1) hFG).symm)
    (by
      ext d ⟨t, y⟩
      rcases hcasesT y with ⟨⟨l, q⟩, i, rfl⟩ | ⟨⟨⟨l, q⟩, hq⟩, r, rfl⟩
      · fin_cases i
        · exact (congrArg (p.app d) (hk₀ d t _)).trans
            (congrArg (fun φ : Δ[1] ⊗ Δ[n + 1] ⟶ S => φ.app d (t, q)) hWR)
        · exact (congrArg (p.app d) (hk₁ d t _)).trans (hθp d t l q)
      · exact (congrArg (p.app d) (hkT d t _ r)).trans (hGTp' d t l ⟨q, hq⟩ r))
    (by
      ext d ⟨⟨l, q⟩, r⟩
      exact (congrArg (fun φ : (fibre p s : SSet.{u}) ⟶ S => φ.app d (F.app d ((l, q), r)))
        (fibre_ι_comp p s)).trans (hR₁ d q).symm)
    (fun m c _ hc => by
      obtain ⟨-, hone, hcT⟩ := ends_of_not_mem_cylinderRim hc
      let l₀ : L _⦋0⦌ := L.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op c.1.1
      let q₀ : (Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
        (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op c.1.2
      refine ⟨(Edge.InvStruct.invStructId (a.app _ (l₀, q₀))).ofEq ?_⟩
      refine (NatTrans.naturality_apply a (SimplexCategory.σ 0).op
        ((l₀, q₀) : (L ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌)).symm.trans ?_
      refine Eq.trans ?_ (Eq.trans (hk₁ (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
        ((L ⊗ Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          ((l₀, q₀) : (L ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌))).symm
        (congrArg (fun w => k.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), w))
          (Subtype.ext (Prod.ext rfl (stdSimplex.ext _ _ fun _ => hone.symm)))))
      refine congrArg (a.app (op ⦋1⦌)) ?_
      exact Eq.trans (congrArg (fun f => (L ⊗ Δ[n + 1] : SSet.{u}).map f
          ((l₀, q₀) : (L ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌))
        (congrArg Quiver.Hom.op (SimplexCategory.eq_const_to_zero (SimplexCategory.σ 0))))
        (Prod.ext rfl ((contractToLast_app_last (n + 1) _ _ (fun i => hN hcT) _).trans
          (stdSimplex.ext _ _ fun i => (hN hcT).symm)).symm))
  have hΨ : ∀ d r (y : (cylinderRim T : SSet.{u}).obj d), Ψ.app d (r, y.1) = k.app d (r, y) :=
    fun d r y => congrArg (fun φ : Δ[1] ⊗ (cylinderRim T : SSet.{u}) ⟶ X => φ.app d (r, y)) hΨk
  -- the filler
  let zero (K : SSet.{u}) : K ⟶ Δ[1] ⊗ K := lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)
  have hWv : (zero Δ[n + 1] ≫ W) ≫ p = v := by
    ext d y
    exact (congrArg (fun φ : Δ[1] ⊗ Δ[n + 1] ⟶ S =>
      φ.app d (endSimplex d 0, y)) hWR).trans (hR₀ d y)
  obtain ⟨F', hF'cone, hF'apex⟩ := exists_hom (p := p) (L := L)
    (zero ((L ⊗ Δ[n + 1]) ⊗ Δ[1]) ≫ Ψ) (zero Δ[n + 1] ≫ W)
    (by
      ext d ⟨l, q⟩
      exact (hΨ d _ ⟨_, end_mem_cylinderRim T d (l, q) 0⟩).trans (hk₀ d _ _))
    (by
      ext d ⟨⟨l, q⟩, r⟩
      exact (congrArg (fun φ : Δ[1] ⊗ ((L ⊗ Δ[n + 1]) ⊗ Δ[1]) ⟶ S =>
        φ.app d (endSimplex d 0, ((l, q), r))) hΨR).trans
          ((hR₀ d q).trans (congrArg (fun φ : Δ[n + 1] ⟶ S => φ.app d q) hWv).symm))
  refine ⟨F', hom_ext ?_ ?_, relativeDiagrams.hom_ext ?_ ?_⟩
  · rw [cone_natural, hF'cone]
    ext d ⟨⟨l, q⟩, r⟩
    exact (hΨ d _ ⟨_, mem_cylinderRim T (b := (l, q.1)) q.2 r⟩).trans
      ((hkT d _ ⟨(l, q.1), q.2⟩ r).trans (hGT₀' d l q r))
  · rw [apex, Category.assoc]
    refine Eq.trans ?_ heT₀
    change ∂Δ[n + 1].ι ≫ apex F' = _
    rw [hF'apex]
    ext d q
    exact hW d _ q
  · rw [diagram_comp_toDiagrams, hF'cone]
    ext d ⟨l, q⟩
    exact (hΨ d _ ⟨_, end_mem_cylinderRim T d (l, q) 1⟩).trans ((hk₁ d _ _).trans (hθ₀ d l q))
  · rw [base_comp_toDiagrams, hF'apex, hWv]

end relativeLimitCones

end InfinityCat
