import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.Stable.DiagramExtension
import Canon.Lemmas.InfinityCat.StronglyFinal
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.InfinityCat.VertexSubcomplex

/-!
# Transfer of initial extensions

An initial extension in maps into `Fun(K, E)` is detected vertex by vertex of `K`, and initial
extensions pass along a correspondence: if a diagram in a simplicial set `Z` over `S` and `M` has
all values initial over `S` and its image in `S` is an initial extension among the maps into a
subcategory that contains the images of vertices final over `M`, then its image in `M` is an
initial extension (the way in which left adjoints preserve colimits, Lurie, *Higher topos theory*,
Proposition 5.2.3.5).

## Main results

* `InfinityCat.IsInitialExtension.of_evalAt`.
* `InfinityCat.IsInitialExtension.map_of_initial_vertices`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {B : SSet.{u}} {A : B.Subcomplex}

/-- Initial extensions of diagrams of maps are detected at the vertices. -/
theorem IsInitialExtension.of_evalAt {K E : SSet.{u}} {z : B ⟶ (ihom K).obj E}
    (h : ∀ k, IsInitialExtension A.ι (z ≫ SSet.evalAt E k)) : IsInitialExtension A.ι z := by
  rw [isInitialExtension_iff_unionProd]
  intro n f hf
  let U := A.unionProd (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)
  let Q : SSet.{u} := Δ[n + 1] ⊗ K
  let P : Q.Subcomplex := (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).preimage (fst _ _)
  let toU : (A.unionProd P : SSet.{u}) ⟶ (U : SSet.{u}) :=
    Subcomplex.lift ((A.unionProd P).ι ≫ B ◁ fst _ _) (by
      rintro d _ ⟨x, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2 ((Subcomplex.mem_unionProd_iff _ _ _).1 x.2))
  obtain ⟨F, hF⟩ := IsInitialExtension.exists_extension (S := A) P
    (fun q => by simp [P, boundary_obj_eq_univ])
    (lift ((A.unionProd P).ι ≫ snd _ _ ≫ snd _ _) toU ≫ MonoidalClosed.uncurry f)
    (fun m b _ hb => by
      have hs : Function.Surjective (stdSimplex.asOrderHom b.1) := by
        by_contra h
        exact hb h
      obtain ⟨i, hi⟩ := hs 0
      have h0 : stdSimplex.asOrderHom b.1 0 = 0 :=
        le_antisymm (((stdSimplex.asOrderHom b.1).monotone (Fin.zero_le i)).trans hi.le)
          (Fin.zero_le _)
      convert h (K.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b.2) using 1
      rw [← hf, comp_evalAt]
      simp only [MonoidalClosed.uncurry_natural_left]
      ext d x
      refine congrArg ((MonoidalClosed.uncurry f).app d) (Prod.ext rfl (Subtype.ext
        (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => ?_))))
      exact h0)
  refine ⟨MonoidalClosed.curry (lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _)) ≫ F),
    MonoidalClosed.uncurry_injective ?_⟩
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  ext d ⟨k, ⟨b, y⟩, hy⟩
  exact congrArg (fun φ => φ.app d ⟨(b, (y, k)),
    (Subcomplex.mem_unionProd_iff _ _ _).2 ((Subcomplex.mem_unionProd_iff _ _ _).1 hy)⟩) hF

/-- **Initial extensions pass along a correspondence.** -/
theorem IsInitialExtension.map_of_initial_vertices {Z S S' M : SSet.{u}} {π : Z ⟶ S} {b : Z ⟶ M}
    (j : S' ⟶ S) [Mono j]
    (hj : ∀ {T : SSet.{u}} (g : T ⟶ S), (∀ v : T _⦋0⦌, ∃ v', j.app _ v' = g.app _ v) →
      ∃ g' : T ⟶ S', g' ≫ j = g)
    {w : B ⟶ Z} {w' : B ⟶ S'} (hw : w ≫ π = w' ≫ j)
    (hinit : ∀ x, IsInitialOver π (w.app _ x)) (hext : IsInitialExtension A.ι w')
    (hfin : ∀ y, ∃ z, b.app _ z = y ∧ IsFinalOver b z ∧ ∃ v', j.app _ v' = π.app _ z) :
    IsInitialExtension A.ι (w ≫ b) := by
  classical
  rw [isInitialExtension_iff_unionProd]
  intro n f hf
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let U := A.unionProd D
  choose g hgb hgfin hgπ using hfin
  -- the given diagram at the first vertex, final vertices at the others
  let start : (U : SSet.{u}).Subcomplex :=
    { obj := fun _ => {x | ∀ l, stdSimplex.asOrderHom x.1.2 l = 0}
      map := fun φ _ hx l => hx (φ.unop.toOrderHom l) }
  let m : (U : SSet.{u}) _⦋0⦌ → Z _⦋0⦌ := fun x =>
    if stdSimplex.asOrderHom x.1.2 0 = 0 then w.app _ x.1.1 else g (f.app _ x)
  obtain ⟨m₀, hm₀⟩ := exists_hom_vertexSubcomplex m
  obtain ⟨G, hG₀, hG₁⟩ := exists_glue start (vertexSubcomplex (U : SSet.{u}))
    (start ⊔ vertexSubcomplex (U : SSet.{u})) le_rfl (start.ι ≫ U.ι ≫ fst _ _ ≫ w) m₀
    (fun d x hs hx => by
      obtain ⟨v, hv⟩ := exists_eq_map_const ⟨x, hx⟩
      have hvs : stdSimplex.asOrderHom v.1.2 0 = 0 := by
        have := hs 0
        rw [show x = (U : SSet.{u}).map _ v from congrArg Subtype.val hv] at this
        exact this
      refine Eq.trans ?_ ((congrArg (m₀.app d) hv).trans ((NatTrans.naturality_apply m₀ _ _).trans
        (congrArg (Z.map _) ((hm₀ v).trans (if_pos hvs))))).symm
      refine Eq.trans ?_ (NatTrans.naturality_apply w _ _)
      exact congrArg (w.app d) (congrArg (fun z => z.1.1) (congrArg Subtype.val hv)))
  have hfs : ∀ {d} (x : (U : SSet.{u}).obj d), x ∈ start.obj d →
      b.app d (w.app d x.1.1) = f.app d x := fun {d} x hx => by
    refine (congrArg (fun φ => φ.app d x.1.1) hf).symm.trans (congrArg (f.app d) ?_)
    exact Subtype.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => (hx l).symm))
  obtain ⟨f', hf', hf'b⟩ := IsFinalOver.exists_extension (π := b)
    (start ⊔ vertexSubcomplex (U : SSet.{u})) (fun x => Or.inr (mem_vertexSubcomplex x)) G f
    (by
      ext d ⟨x, hx⟩
      rcases hx with h | h
      · exact (congrArg (b.app d) (hG₀ d x _ h)).trans (hfs x h)
      · obtain ⟨v, hv⟩ := exists_eq_map_const ⟨x, h⟩
        refine (congrArg (b.app d) ((hG₁ d x _ h).trans ((congrArg (m₀.app d) hv).trans
          ((NatTrans.naturality_apply m₀ _ _).trans (congrArg (Z.map _) (hm₀ v)))))).trans ?_
        refine (NatTrans.naturality_apply b _ _).trans ?_
        refine Eq.trans ?_ ((congrArg (f.app d) (congrArg Subtype.val hv)).trans
          (NatTrans.naturality_apply f _ _)).symm
        refine congrArg (M.map _) ?_
        simp only [m]
        split_ifs with h0
        · exact hfs v fun l => (congrArg _ (Subsingleton.elim (α := Fin 1) l 0)).trans h0
        · exact hgb _)
    (fun k s _ hs => by
      let x := (U : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last (k + 1))).op s
      have hx : stdSimplex.asOrderHom x.1.2 0 ≠ 0 := fun h => hs (Or.inl fun l =>
        le_antisymm (((stdSimplex.asOrderHom s.1.2).monotone (Fin.le_last l)).trans h.le)
          (Fin.zero_le _))
      refine (congrArg (IsFinalOver b) ?_).mpr (hgfin (f.app _ x))
      refine (hG₁ _ _ _ (mem_vertexSubcomplex _)).trans ?_
      rw [hm₀]
      exact if_neg hx)
  have hf'G : ∀ {d} (x : (U : SSet.{u}).obj d) (hx : x ∈ start.obj d),
      f'.app d x = w.app d x.1.1 := fun {d} x hx =>
    (congrArg (fun φ => φ.app d ⟨x, Or.inl hx⟩) hf').trans (hG₀ d x _ hx)
  -- its image extends
  obtain ⟨f'', hf''⟩ := hj (f' ≫ π) fun x => by
    rw [NatTrans.comp_app_apply, show f'.app _ x = G.app _ ⟨x, Or.inr (mem_vertexSubcomplex x)⟩ from
      congrArg (fun φ => φ.app _ ⟨x, Or.inr (mem_vertexSubcomplex x)⟩) hf',
      hG₁ _ x (Or.inr (mem_vertexSubcomplex x)) (mem_vertexSubcomplex x), hm₀]
    simp only [m]
    split_ifs
    · exact ⟨w'.app _ x.1.1, (congrArg (fun φ => φ.app _ x.1.1) hw).symm⟩
    · exact hgπ _
  obtain ⟨V, hV⟩ := isInitialExtension_iff_unionProd.1 hext n f'' (by
    rw [← cancel_mono j, ← hw]
    simp only [Category.assoc, hf'']
    ext d x
    exact congrArg (π.app d) (hf'G
      ((Subcomplex.unionProd.ι₁ A D).app d (x, (const (boundaryVertex n 0) : B ⟶ _).app d x))
      fun _ => rfl))
  -- and so does the diagram
  obtain ⟨F, hF, -⟩ := IsInitialOver.exists_extension (π := π) U
    (fun q => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [D, boundary_obj_eq_univ])))
    f' (V ≫ j) (by rw [← hf'', ← Category.assoc, hV])
    (fun k s _ hs => by
      have hD : Function.Surjective (stdSimplex.asOrderHom s.2) := by
        by_contra h
        exact hs ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
      obtain ⟨i, hi⟩ := hD 0
      refine (congrArg (IsInitialOver π) (hf'G _ fun l => ?_)).mpr (hinit _)
      exact le_antisymm (((stdSimplex.asOrderHom s.2).monotone (Fin.zero_le i)).trans hi.le)
        (Fin.zero_le _))
  exact ⟨F ≫ b, by rw [← Category.assoc, hF, hf'b]⟩

end InfinityCat
