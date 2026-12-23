import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.RelativeCones
import Canon.Lemmas.InfinityCat.RelativelyInitial

/-!
# Colimits relative to a coCartesian fibration

A cone in a coCartesian fibration over a quasicategory is initial over the diagrams as soon as
it becomes a colimit cocone in a fibre whenever it is pushed forward along an edge of the base
(Lurie, *Higher topos theory*, Propositions 4.3.1.9 and 4.3.1.10).  A boundary of cones is pushed
forward to the fibre over the last vertex of its simplex, filled there, and pulled back along the
coCartesian edges.

## Main definitions and results

* `InfinityCat.relativeCones.IsColimitInFibre`, `InfinityCat.relativeCones.IsCoCartesianPath`
* `InfinityCat.relativeCones.isInitialOver_toDiagrams`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The contraction of a simplex onto its last vertex: at the end `0` it is the identity, at the
end `1` constant. -/
def contractToLast (n : ℕ) : (Δ[1] ⊗ Δ[n] : SSet.{u}) ⟶ Δ[n] :=
  mapOfPair ⟨fun x => if x.1 = 0 then x.2 else Fin.last n, fun x y h => by
    dsimp only
    split_ifs with hx hy hy
    · exact h.2
    · exact Fin.le_last _
    · exact absurd (le_antisymm (h.1.trans hy.le) (Fin.zero_le _)) hx
    · exact le_rfl⟩

/-- At the end `0` the contraction is the identity. -/
theorem contractToLast_app_zero (n : ℕ) (d : SimplexCategoryᵒᵖ) (y : (Δ[n] : SSet.{u}).obj d) :
    (contractToLast n).app d (endSimplex d 0, y) = y :=
  stdSimplex.ext _ _ fun _ => rfl

/-- At the end `1` the contraction is constant at the last vertex. -/
theorem contractToLast_app_one (n : ℕ) (d : SimplexCategoryᵒᵖ) (y : (Δ[n] : SSet.{u}).obj d) :
    (contractToLast n).app d (endSimplex d 1, y) =
      (const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : (Δ[n] : SSet.{u}) ⟶ Δ[n]).app d y :=
  stdSimplex.ext _ _ fun _ => rfl

/-- At the last vertex the contraction is constant. -/
theorem contractToLast_app_last (n : ℕ) (d : SimplexCategoryᵒᵖ) (y : (Δ[n] : SSet.{u}).obj d)
    (hy : ∀ l, stdSimplex.asOrderHom y l = Fin.last n) (s : (Δ[1] : SSet.{u}).obj d) :
    (contractToLast n).app d (s, y) =
      (const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : (Δ[n] : SSet.{u}) ⟶ Δ[n]).app d y :=
  stdSimplex.ext _ _ fun l => by
    change (if stdSimplex.asOrderHom s l = 0 then stdSimplex.asOrderHom y l else Fin.last n) =
      Fin.last n
    split_ifs
    · exact hy l
    · rfl

namespace relativeCones

variable {X S L : SSet.{u}} {p : X ⟶ S}

/-- The cone of the vertex `z` is a colimit cocone in the fibre that contains it. -/
def IsColimitInFibre (z : (relativeCones p L) _⦋0⦌) : Prop :=
  ∀ (s : S _⦋0⦌) (h : L ⊗ Δ[1] ⟶ (fibre p s : SSet.{u})) (x : (fibre p s : SSet.{u}) _⦋0⦌),
    h ≫ (fibre p s).ι = coneAt z → x.1 = apexAt z → IsColimitCocone h x

/-- A path of cones all whose edges are coCartesian: a transport of its first cone. -/
def IsCoCartesianPath (c : Δ[1] ⟶ relativeCones p L) : Prop :=
  IsCoCartesianEdge p (SSet.yonedaEquiv (apex c)) ∧
    ∀ y : (L ⊗ Δ[1] : SSet.{u}) _⦋0⦌, IsCoCartesianEdge p (SSet.yonedaEquiv
      (lift (const y) (𝟙 _) ≫ MonoidalClosed.uncurry (c ≫ pullback.fst _ _)))

/-- **A cone is initial over its diagram** in a coCartesian fibration over a quasicategory when
all its transports are colimit cocones in their fibres. -/
theorem isInitialOver_toDiagrams (hp : IsCoCartesianFibration p) [Quasicategory S]
    (z : (relativeCones p L) _⦋0⦌)
    (hz : ∀ c : Δ[1] ⟶ relativeCones p L, c.app _ (stdSimplex.obj₀Equiv.symm 0) = z →
      IsCoCartesianPath c → IsColimitInFibre (c.app _ (stdSimplex.obj₀Equiv.symm 1))) :
    IsInitialOver (toDiagrams p L) z := by
  intro n σ τ hστ hσ₀
  have := hp.1
  let Y : SSet.{u} := (∂Δ[n + 1] : SSet.{u})
  let G : (L ⊗ Y) ⊗ Δ[1] ⟶ X := cone σ
  let e : Y ⟶ X := apex σ
  let a : L ⊗ Δ[n + 1] ⟶ X := relativeDiagrams.diagram τ
  let v : Δ[n + 1] ⟶ S := relativeDiagrams.base τ
  let s : S _⦋0⦌ := v.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)))
  have hev : e ≫ p = ∂Δ[n + 1].ι ≫ v := by
    rw [← base_comp_toDiagrams, hστ, relativeDiagrams.base, Category.assoc]
  have hG₀ : ι₀ ≫ G = L ◁ ∂Δ[n + 1].ι ≫ a := by
    rw [← diagram_comp_toDiagrams, hστ, relativeDiagrams.diagram_natural]
  have hap : a ≫ p = snd _ _ ≫ v := relativeDiagrams.diagram_comp τ
  -- the base, pushed to the last vertex
  let R : Δ[1] ⊗ Δ[n + 1] ⟶ S := contractToLast (n + 1) ≫ v
  have hR₀ : ∀ d y, R.app d (endSimplex d 0, y) = v.app d y := fun d y =>
    congrArg (v.app d) (contractToLast_app_zero (n + 1) d y)
  have hconst : ∀ d y, v.app d ((const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) :
      (Δ[n + 1] : SSet.{u}) ⟶ Δ[n + 1]).app d y) =
        (const s : (Δ[n + 1] : SSet.{u}) ⟶ S).app d y := fun d y =>
    NatTrans.naturality_apply v _ _
  have hR₁ : ∀ d y, R.app d (endSimplex d 1, y) =
      (const s : (Δ[n + 1] : SSet.{u}) ⟶ S).app d y := fun d y =>
    (congrArg (v.app d) (contractToLast_app_one (n + 1) d y)).trans (hconst d y)
  -- the data pushed forward
  obtain ⟨eT, heTp, heT₀, heTedge⟩ := hp.exists_transport_homotopy e (Δ[1] ◁ ∂Δ[n + 1].ι ≫ R) (by
    ext d y
    exact (hR₀ d y.1).trans (congrArg (fun φ : Y ⟶ S => φ.app d y) hev).symm)
  obtain ⟨aT, haTp, haT₀, haTedge⟩ := hp.exists_transport_homotopy a
      (Δ[1] ◁ snd L Δ[n + 1] ≫ R) (by
    ext d ⟨l, y⟩
    exact (hR₀ d y).trans (congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ S => φ.app d (l, y)) hap).symm)
  have heTp' : ∀ d r (y : Y.obj d), p.app d (eT.app d (r, y)) = R.app d (r, y.1) := fun d r y =>
    congrArg (fun φ : Δ[1] ⊗ Y ⟶ S => φ.app d (r, y)) heTp
  have haTp' : ∀ d r l y, p.app d (aT.app d (r, (l, y))) = R.app d (r, y) := fun d r l y =>
    congrArg (fun φ : Δ[1] ⊗ (L ⊗ Δ[n + 1]) ⟶ S => φ.app d (r, (l, y))) haTp
  have heT₀' : ∀ d (y : Y.obj d), eT.app d (endSimplex d 0, y) = e.app d y := fun d y =>
    congrArg (fun φ : Y ⟶ X => φ.app d y) heT₀
  have haT₀' : ∀ d l y, aT.app d (endSimplex d 0, (l, y)) = a.app d (l, y) := fun d l y =>
    congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ X => φ.app d (l, y)) haT₀
  let S₀ : (L ⊗ Y : SSet.{u}).Subcomplex := ⊥
  obtain ⟨g, hg₀, hg₁, -⟩ := exists_homotopyOnEnds S₀ (Δ[1] ◁ (S₀.ι ▷ Δ[1]) ≫ snd _ _ ≫ G)
    (Δ[1] ◁ (L ◁ ∂Δ[n + 1].ι) ≫ aT) (Δ[1] ◁ snd L Y ≫ eT)
    (fun d _ b => b.2.elim) (fun d _ b => b.2.elim)
  have hcases : ∀ {d} (y : (cylinderRim S₀ : SSet.{u}).obj d),
      ∃ (b : (L ⊗ Y).obj d) (i : Fin 2),
          y = ⟨(b, endSimplex d i), end_mem_cylinderRim S₀ d b i⟩ := fun {d} y => by
    rcases (Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2 with h | h
    · obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
      exact ⟨y.1.1, i, Subtype.ext (Prod.ext rfl hi)⟩
    · exact h.elim
  obtain ⟨GT, hGTp, hGTg, hGT₀, hGTedge⟩ := hp.exists_transport_of_mono (cylinderRim S₀).ι G
    (Δ[1] ◁ (fst _ _ ≫ snd L Y ≫ ∂Δ[n + 1].ι) ≫ R) g (by
      ext d ⟨⟨l, y⟩, r⟩
      exact (hR₀ d y.1).trans ((congrArg (fun φ : Y ⟶ S => φ.app d y) hev).symm.trans
        (congrArg (fun φ : (L ⊗ Y) ⊗ Δ[1] ⟶ S => φ.app d ((l, y), r)) (cone_comp σ)).symm))
    (by
      ext d ⟨r, y⟩
      obtain ⟨⟨l, q⟩, i, rfl⟩ := hcases y
      fin_cases i
      · exact (congrArg (p.app d) (hg₀ d r _)).trans (haTp' d r l q.1)
      · exact (congrArg (p.app d) (hg₁ d r _)).trans (heTp' d r q))
    (by
      ext d y
      obtain ⟨⟨l, q⟩, i, rfl⟩ := hcases y
      fin_cases i
      · exact (hg₀ d _ _).trans ((haT₀' d l q.1).trans
          (congrArg (fun φ : L ⊗ Y ⟶ X => φ.app d (l, q)) hG₀).symm)
      · exact (hg₁ d _ _).trans ((heT₀' d q).trans
          (congrArg (fun φ : L ⊗ Y ⟶ X => φ.app d (l, q)) (ι₁_cone σ)).symm))
    (fun k => by
      obtain ⟨⟨l, q⟩, i, rfl⟩ := hcases k
      fin_cases i
      · convert haTedge (l, q.1) using 2
        ext d t
        refine Eq.trans (congrArg (fun w => g.app d (t, w)) ?_) (hg₀ d t ((const (X := (Δ[1] : SSet.{u})) ((l, q) : (L ⊗ Y) _⦋0⦌)).app d t))
        exact Subtype.ext (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))
      · convert heTedge q using 2
        ext d t
        refine Eq.trans (congrArg (fun w => g.app d (t, w)) ?_) (hg₁ d t ((const (X := (Δ[1] : SSet.{u})) ((l, q) : (L ⊗ Y) _⦋0⦌)).app d t))
        exact Subtype.ext (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl)))
  have hGTp' : ∀ d r l (y : Y.obj d) t, p.app d (GT.app d (r, ((l, y), t))) = R.app d (r, y.1) :=
    fun d r l y t => congrArg (fun φ : Δ[1] ⊗ ((L ⊗ Y) ⊗ Δ[1]) ⟶ S => φ.app d (r, ((l, y), t))) hGTp
  have hGTg' : ∀ d r (y : (cylinderRim S₀ : SSet.{u}).obj d), GT.app d (r, y.1) = g.app d (r, y) :=
    fun d r y => congrArg (fun φ : Δ[1] ⊗ (cylinderRim S₀ : SSet.{u}) ⟶ X => φ.app d (r, y)) hGTg
  have hGT₀' : ∀ d l (y : Y.obj d) t,
      GT.app d (endSimplex d 0, ((l, y), t)) = G.app d ((l, y), t) := fun d l y t =>
    congrArg (fun φ : (L ⊗ Y) ⊗ Δ[1] ⟶ X => φ.app d ((l, y), t)) hGT₀
  have hGTaT : ∀ d r l (y : Y.obj d),
      GT.app d (r, ((l, y), endSimplex d 0)) = aT.app d (r, (l, y.1)) := fun d r l y =>
    (hGTg' d r ⟨_, end_mem_cylinderRim S₀ d (l, y) 0⟩).trans (hg₀ d r _)
  have hGTeT : ∀ d r l (y : Y.obj d),
      GT.app d (r, ((l, y), endSimplex d 1)) = eT.app d (r, y) := fun d r l y =>
    (hGTg' d r ⟨_, end_mem_cylinderRim S₀ d (l, y) 1⟩).trans (hg₁ d r _)
  -- the transport of the first cone
  let b₀ : Y _⦋0⦌ := boundaryVertex n 0
  obtain ⟨c, hcone, hapex⟩ := exists_hom (p := p) (L := L) (T := Δ[1])
    (lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _ ≫ lift (𝟙 L) (const b₀)) (snd _ _)) ≫ GT)
    (lift (𝟙 _) (const b₀) ≫ eT) (by ext d ⟨l, r⟩; exact hGTeT d r l _) (by
      ext d ⟨⟨l, r⟩, t⟩
      exact (hGTp' d r l _ t).trans (heTp' d r _).symm)
  have hc₀ : c.app _ (stdSimplex.obj₀Equiv.symm 0) = z := by
    rw [← hσ₀]
    have h : (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ c =
        (const b₀ : Δ[0] ⟶ Y) ≫ σ := by
      refine hom_ext ?_ ?_
      · rw [cone_natural, cone_natural, hcone]
        ext d ⟨⟨l, q⟩, t⟩
        exact hGT₀' d l _ t
      · rw [apex, apex, Category.assoc, Category.assoc]
        change (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ apex c = _
        rw [hapex]
        ext d q
        exact heT₀' d _
    have h' := congrArg SSet.yonedaEquiv h
    rwa [const_comp, const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'
  have hc : IsCoCartesianPath c := by
    refine ⟨?_, fun y => ?_⟩
    · rw [hapex]
      exact heTedge b₀
    · convert hGTedge ((y.1, b₀), y.2) using 2
      ext d t
      exact congrArg (fun φ : (L ⊗ Δ[1]) ⊗ Δ[1] ⟶ X => φ.app d
        (((L.map (SimplexCategory.const d.unop ⦋0⦌ 0).op) y.1, t),
          (Δ[1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op y.2)) hcone
  -- the fibre over the last vertex
  let one (T : SSet.{u}) : T ⟶ Δ[1] ⊗ T := lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 T)
  have ha₁ : (one (L ⊗ Δ[n + 1]) ≫ aT) ≫ p = const s := by
    ext d ⟨l, y⟩
    exact (haTp' d _ l y).trans (hR₁ d y)
  have he₁ : (one Y ≫ eT) ≫ p = const s := by
    ext d y
    exact (heTp' d _ y).trans (hR₁ d y.1)
  have hG₁ : (one ((L ⊗ Y) ⊗ Δ[1]) ≫ GT) ≫ p = const s := by
    ext d ⟨⟨l, y⟩, t⟩
    exact (hGTp' d _ l y t).trans (hR₁ d y.1)
  let a' : L ⊗ Δ[n + 1] ⟶ (fibre p s : SSet.{u}) :=
    Subcomplex.lift _ (range_le_fibre p s _ ha₁)
  let e' : Y ⟶ (fibre p s : SSet.{u}) := Subcomplex.lift _ (range_le_fibre p s _ he₁)
  let G' : (L ⊗ Y) ⊗ Δ[1] ⟶ (fibre p s : SSet.{u}) :=
    Subcomplex.lift _ (range_le_fibre p s _ hG₁)
  obtain ⟨F, w, hFG, hwe, hF₀, hF₁⟩ := exists_cone_extension a' G' e'
    (by ext d ⟨l, y⟩; exact Subtype.ext (hGTaT d _ l y))
    (by ext d ⟨l, y⟩; exact Subtype.ext (hGTeT d _ l y))
    (hz c hc₀ hc s _ _ (by
      rw [coneAt_app, hcone]
      ext d ⟨l, t⟩
      rfl) (by
      refine Eq.trans ?_ (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ X =>
        φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hapex).symm
      exact congrArg (fun r => eT.app (op ⦋0⦌) (r, b₀)) (stdSimplex.ext _ _ fun _ => rfl)))
  -- pulled back
  have hN : ∀ {m : ℕ} {y : (Δ[n + 1] : SSet.{u}) _⦋m⦌}, y ∉ (∂Δ[n + 1] : Subcomplex.{u} _).obj _ →
      stdSimplex.asOrderHom y (Fin.last m) = Fin.last (n + 1) := fun {m y} hy => by
    have hs : Function.Surjective (stdSimplex.asOrderHom y) := by
      by_contra h
      exact hy h
    obtain ⟨i, hi⟩ := hs (Fin.last _)
    exact le_antisymm (Fin.le_last _)
      (hi.ge.trans ((stdSimplex.asOrderHom y).monotone (Fin.le_last i)))
  have hinv : ∀ k : Y _⦋0⦌, (∀ l, stdSimplex.asOrderHom k.1 l = Fin.last (n + 1)) →
      Nonempty (Edge.mk' (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ eT))).InvStruct := fun k hk => by
    refine (heTedge k).invStruct_of_degenerate (s := s) ?_
    refine (heTp' (op ⦋1⦌) _ _).trans ?_
    exact (congrArg (v.app _) (contractToLast_app_last (n + 1) (op ⦋1⦌) _ (fun l => hk _) _)).trans
      ((hconst (op ⦋1⦌) _).trans (congrArg (fun f => S.map f s)
        (congrArg Quiver.Hom.op (SimplexCategory.eq_const_to_zero (SimplexCategory.σ 0)).symm)))
  obtain ⟨W, hWeT, hW₁, hWR⟩ := exists_lift_homotopy_one (p := p)
    (∂Δ[n + 1] : Subcomplex.{u} _) (fun b => by
      rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]; exact Set.mem_univ b)
    eT (w ≫ (fibre p s).ι) R
    (by ext d y; exact (congrArg (fun φ : Y ⟶ (fibre p s : SSet.{u}) => (φ.app d y).1) hwe).symm)
    heTp
    (by
      ext d y
      exact (congrArg (fun φ : (fibre p s : SSet.{u}) ⟶ S => φ.app d (w.app d y))
        (fibre_ι_comp p s)).trans (hR₁ d y).symm)
    (fun m b _ hb => hinv _ fun _ => hN hb)
  let T : (L ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[n + 1] : Subcomplex.{u} _).preimage (snd L Δ[n + 1])
  let ε : (T : SSet.{u}) ⟶ L ⊗ Y := lift (T.ι ≫ fst _ _)
    (Subcomplex.lift (T.ι ≫ snd _ _) (by
      rintro d _ ⟨q, rfl⟩
      exact q.2))
  have hW : ∀ d r (y : Y.obj d), W.app d (r, y.1) = eT.app d (r, y) := fun d r y =>
    congrArg (fun φ : Δ[1] ⊗ Y ⟶ X => φ.app d (r, y)) hWeT
  obtain ⟨k, hk₀, hk₁, hkT⟩ := exists_homotopyOnEnds T (Δ[1] ◁ (ε ▷ Δ[1]) ≫ GT) aT
    (Δ[1] ◁ snd L Δ[n + 1] ≫ W)
    (fun d r b => hGTaT d r _ _)
    (fun d r b => (hGTeT d r _ _).trans (hW d r ⟨b.1.2, b.2⟩).symm)
  have hcasesT : ∀ {d} (y : (cylinderRim T : SSet.{u}).obj d),
      (∃ (b : (L ⊗ Δ[n + 1] : SSet.{u}).obj d) (i : Fin 2),
          y = ⟨(b, endSimplex d i), end_mem_cylinderRim T d b i⟩) ∨
        ∃ (b : (T : SSet.{u}).obj d) (r : (Δ[1] : SSet.{u}).obj d),
          y = ⟨(b.1, r), mem_cylinderRim T b.2 r⟩ := fun {d} y => by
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
        · exact (hk₀ d _ _).trans
            (congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ (fibre p s : SSet.{u}) => (φ.app d (l, q)).1)
              hF₀).symm
        · exact (hk₁ d _ _).trans
            ((congrArg (fun φ : Δ[n + 1] ⟶ X => φ.app d q) hW₁).trans
            (congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ (fibre p s : SSet.{u}) => (φ.app d (l, q)).1)
              hF₁).symm)
      · exact (hkT d _ _ r).trans (congrArg (fun φ : (L ⊗ Y) ⊗ Δ[1] ⟶ (fibre p s : SSet.{u}) =>
          (φ.app d ((l, ⟨q, hq⟩), r)).1) hFG).symm)
    (by
      ext d ⟨t, y⟩
      rcases hcasesT y with ⟨⟨l, q⟩, i, rfl⟩ | ⟨⟨⟨l, q⟩, hq⟩, r, rfl⟩
      · fin_cases i
        · exact (congrArg (p.app d) (hk₀ d t _)).trans (haTp' d t l q)
        · exact (congrArg (p.app d) (hk₁ d t _)).trans
            (congrArg (fun φ : Δ[1] ⊗ Δ[n + 1] ⟶ S => φ.app d (t, q)) hWR)
      · exact (congrArg (p.app d) (hkT d t _ r)).trans (hGTp' d t l ⟨q, hq⟩ r))
    (by
      ext d ⟨⟨l, q⟩, r⟩
      exact (congrArg (fun φ : (fibre p s : SSet.{u}) ⟶ S => φ.app d (F.app d ((l, q), r)))
        (fibre_ι_comp p s)).trans (hR₁ d q).symm)
    (fun m b _ hb => by
      obtain ⟨-, hone, hbT⟩ := ends_of_not_mem_cylinderRim hb
      let q : Y _⦋0⦌ := ⟨(Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b.1.2, by
        rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]; exact Set.mem_univ _⟩
      refine (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ X =>
        Nonempty (Edge.mk' (SSet.yonedaEquiv φ)).InvStruct) ?_).mpr (hinv q (fun _ => hN hbT))
      ext d t
      refine Eq.trans ?_ (hW d t ((const q : (Δ[1] : SSet.{u}) ⟶ Y).app d t))
      refine Eq.trans ?_ (hk₁ d t ((L.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (L.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b.1.1)),
          ((const q : (Δ[1] : SSet.{u}) ⟶ Y).app d t).1))
      exact congrArg (fun w => k.app d (t, w))
        (Subtype.ext (Prod.ext rfl (stdSimplex.ext _ _ fun _ => hone))))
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
      exact (hΨ d _ ⟨_, end_mem_cylinderRim T d (l, q) 1⟩).trans (hk₁ d _ _))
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
    exact (hΨ d _ ⟨_, end_mem_cylinderRim T d (l, q) 0⟩).trans ((hk₀ d _ _).trans (haT₀' d l q))
  · rw [base_comp_toDiagrams, hF'apex, hWv]

end relativeCones

end InfinityCat
