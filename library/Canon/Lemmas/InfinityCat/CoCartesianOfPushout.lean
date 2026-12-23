import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.Stable.ConeConverse
import Canon.Lemmas.InfinityCat.Stable.RelativeExtension
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# CoCartesian edges from pushout squares

Let `p : X ⟶ Y` be an inner fibration of quasicategories and `z` a square in `X` that is a
pushout, has a pushout as image in `Y`, and whose two corners on the first side are initial
over `p`.  Then the opposite side of `z` is `p`-coCartesian (the criterion of Lurie, *Higher
topos theory*, Proposition 4.3.1.9 for relative pushouts).

A family of arrows over a simplex that begins with this side is completed to a family of squares,
the first side constant, and filled by the universal property of the pushout over the base.

## Main results

* `InfinityCat.isCoCartesianEdge_of_isPushoutSquare`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace CoCartesianOfPushout

variable {X Y : SSet.{u}} {n : ℕ}

/-- The simplices of a simplex all of whose vertices are `i`. -/
def vertexPart (m : ℕ) (i : Fin (m + 1)) : (Δ[m] : SSet.{u}).Subcomplex where
  obj _ := {x | ∀ l, stdSimplex.asOrderHom x l = i}
  map φ _ hx l := hx (φ.unop.toOrderHom l)

/-- The part of a family of squares on the first side and at the first vertex. -/
def sourcePart (n : ℕ) : ((Δ[1] ⊗ Δ[1]) ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
  (vertexPart 1 0).preimage (fst _ _ ≫ fst _ _) ⊔ (vertexPart (n + 1) 0).preimage (snd _ _)

/-- The part of a family of squares on the last side. -/
def sidePart (n : ℕ) : ((Δ[1] ⊗ Δ[1]) ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
  (vertexPart 1 1).preimage (fst _ _ ≫ fst _ _)

/-- The side out of the second corner of the span. -/
noncomputable def pushoutSide : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)

theorem pushoutSide_app {d} {x : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj d}
    (hx : x.1 ∈ (vertexPart 1 1).obj d) : pushoutSide.app d x.2 = x :=
  Prod.ext (SSet.stdSimplex.ext _ _ fun l => (hx l).symm) rfl

theorem eq_vertex {d} {j : (Δ[n + 1] : SSet.{u}).obj d}
    (hj : j ∈ (vertexPart (n + 1) 0).obj d) :
    ∃ h : j ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj d, ∀ {W : SSet.{u}} (y : W.obj d),
      ((const (boundaryVertex n 0) : W ⟶ _).app d y : (∂Δ[n + 1] : SSet.{u}).obj d) = ⟨j, h⟩ := by
  refine ⟨fun hs => ?_, fun y => Subtype.ext (SSet.stdSimplex.ext _ _ fun l => (hj l).symm)⟩
  obtain ⟨l, hl⟩ := hs 1
  exact absurd ((hj l).symm.trans hl) (Fin.zero_ne_one)

/-- The contraction of a simplex to its first vertex. -/
def contraction (n : ℕ) : (Δ[1] : SSet.{u}) ⊗ Δ[n + 1] ⟶ Δ[n + 1] :=
  mapOfPair ⟨fun x => if x.1 = 0 then 0 else x.2, fun x y h => by
    dsimp only
    split_ifs with hx hy hy
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd (le_antisymm (h.1.trans hy.le) (Fin.zero_le _)) hx
    · exact h.2⟩

theorem contraction_app {d} (t : (Δ[1] : SSet.{u}).obj d) (j : (Δ[n + 1] : SSet.{u}).obj d)
    (l) : stdSimplex.asOrderHom ((contraction n).app d (t, j)) l =
      if stdSimplex.asOrderHom t l = 0 then 0 else stdSimplex.asOrderHom j l :=
  rfl

/-- The retraction of the cylinder on a simplex that collapses the start of the vertex `1`. -/
def retraction (n : ℕ) : (Δ[1] : SSet.{u}) ⊗ Δ[n + 2] ⟶ Δ[n + 2] :=
  mapOfPair ⟨fun x => if x.1 = 0 ∧ x.2 = 1 then 0 else x.2, fun x y h => by
    dsimp only
    split_ifs with hx hy hy
    · exact le_rfl
    · exact Fin.zero_le _
    · obtain hx1 | hx1 := eq_or_ne x.2 0
      · exact hx1.le
      · refine absurd ⟨le_antisymm (h.1.trans hy.1.le) (Fin.zero_le _), le_antisymm ?_ ?_⟩ hx
        · exact h.2.trans hy.2.le
        · exact Fin.one_le_of_ne_zero hx1
    · exact h.2⟩

theorem retraction_app {d} (t : (Δ[1] : SSet.{u}).obj d) (y : (Δ[n + 2] : SSet.{u}).obj d) (l) :
    stdSimplex.asOrderHom ((retraction n).app d (t, y)) l =
      if stdSimplex.asOrderHom t l = 0 ∧ stdSimplex.asOrderHom y l = 1 then 0
      else stdSimplex.asOrderHom y l :=
  rfl

variable [Quasicategory Y] {p : X ⟶ Y}

/-- Families of squares in the base with constant first side and given last side. -/
theorem exists_square_family (y : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Y) (v : Δ[1] ⊗ Δ[n + 1] ⟶ Y)
    (hv : lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ v = pushoutSide ≫ y) :
    ∃ W : (Δ[1] ⊗ Δ[1]) ⊗ Δ[n + 1] ⟶ Y,
      (sourcePart n).ι ≫ W = (sourcePart n).ι ≫ fst _ _ ≫ y ∧
        (sidePart n).ι ≫ W = (sidePart n).ι ≫ lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ v := by
  let B : SSet.{u} := (Δ[1] ⊗ Δ[1]) ⊗ Δ[n + 1]
  obtain ⟨G, hGs, hGv⟩ := exists_glue (sourcePart n) (sidePart n) (sourcePart n ⊔ sidePart n)
    le_rfl ((sourcePart n).ι ≫ fst _ _ ≫ y)
    ((sidePart n).ι ≫ lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ v) (fun d x hs hv' => by
      rcases hs with h | h
      · exact absurd ((hv' 0).symm.trans (h 0)) (by decide)
      · refine ((congrArg (y.app d) (pushoutSide_app hv')).symm.trans
          (congrArg (fun φ => φ.app d x.1.2) hv).symm).trans ?_
        exact congrArg (fun j => v.app d (x.1.2, j))
          (SSet.stdSimplex.ext _ _ fun l => (h l).symm))
  let A : B.Subcomplex := sourcePart n ⊔ sidePart n
  let c : Δ[1] ⊗ (A : SSet.{u}) ⟶ A := Subcomplex.lift
    (Δ[1] ◁ A.ι ≫ lift (snd _ _ ≫ fst _ _)
      (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ contraction n)) (by
    rintro d _ ⟨⟨t, x, hx⟩, rfl⟩
    rcases hx with (h | h) | h
    · exact Or.inl (Or.inl h)
    · refine Or.inl (Or.inr fun l => ?_)
      change (if stdSimplex.asOrderHom t l = 0 then 0 else stdSimplex.asOrderHom x.2 l) = 0
      rw [show stdSimplex.asOrderHom x.2 l = 0 from h l, ite_self]
    · exact Or.inr h)
  have hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    obtain h | h := (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) (stdSimplex.asOrderHom b.1.1 0)
    · exact Or.inl (Or.inl fun l => (congrArg _ (Subsingleton.elim (α := Fin 1) l 0)).trans h)
    · exact Or.inr fun l => (congrArg _ (Subsingleton.elim (α := Fin 1) l 0)).trans h
  have := CatTransfer.innerFibration_from Y
  have hq : Quasicategory (Δ[0] : SSet.{u}) :=
    ⟨fun _ _ _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  obtain ⟨l, hl, -, -⟩ := exists_lift_homotopy_zero (p := stdSimplex.isTerminalObj₀.from Y) A hA
    (c ≫ G) (fst _ _ ≫ y) (stdSimplex.isTerminalObj₀.from _)
    (by
      ext d ⟨x, hx⟩
      refine Eq.trans (hGs d ((x.1, _) : B.obj d) ?_ (Or.inr fun l => ?_)) rfl
      · exact (c.app d (stdSimplex.objMk ⟨fun _ => 0, monotone_const⟩, ⟨x, hx⟩)).2
      · exact (contraction_app (stdSimplex.objMk ⟨fun _ => 0, monotone_const⟩) x.2 l).trans
          (if_pos rfl))
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun m b _ hb => by
      have h0 : stdSimplex.asOrderHom b.1.1 0 = 0 := by
        by_contra h
        refine hb (Or.inr fun l => le_antisymm (Fin.le_last _) ?_)
        exact ((by decide : ∀ a : Fin 2, a ≠ 0 → a = 1) _ h).symm.le.trans
          ((stdSimplex.asOrderHom b.1.1).monotone (Fin.zero_le l))
      refine (congrArg (fun φ => IsCoCartesianEdge _ (SSet.yonedaEquiv φ))
        (show _ = const (y.app _ (B.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b).1)
          from ?_)).mpr ?_
      · ext d t
        refine Eq.trans (hGs d _ (c.app d _).2 (Or.inl fun l => ?_)) ?_
        · exact h0
        · exact NatTrans.naturality_apply y _ _
      · rw [SSet.yonedaEquiv_const_one]
        exact isCoCartesianEdge_σ inferInstance _)
  refine ⟨lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ l, ?_, ?_⟩
  all_goals
    ext d ⟨x, hx⟩
    let t : (Δ[1] : SSet.{u}).obj d :=
      (const (stdSimplex.obj₀Equiv.symm 1) : B ⟶ Δ[1]).app d x
  · refine (congrArg (fun φ => φ.app d (t, ⟨x, Or.inl hx⟩)) hl).trans ?_
    refine (hGs d _ (c.app d (t, ⟨x, Or.inl hx⟩)).2 (hx.imp id fun h l => ?_)).trans ?_
    · exact ((contraction_app t x.2 l).trans (if_neg (Fin.zero_ne_one.symm))).trans (h l)
    · rfl
  · refine (congrArg (fun φ => φ.app d (t, ⟨x, Or.inr hx⟩)) hl).trans ?_
    refine (hGv d _ (c.app d (t, ⟨x, Or.inr hx⟩)).2 hx).trans ?_
    exact congrArg (fun j => v.app d (x.1.2, j)) (SSet.stdSimplex.ext _ _ fun l =>
      (contraction_app t x.2 l).trans (if_neg Fin.zero_ne_one.symm))

variable [InnerFibration p] (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)

/-- Families of arrows over a simplex that begin with the side of the pushout fill. -/
theorem exists_filler (hz : IsInitialExtension squareSpan.ι z)
    (hzp : IsInitialExtension squareSpan.ι (z ≫ p))
    (h₀ : ∀ i : Fin 2, IsInitialOver p
      (z.app _ (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm i)))
    (g : Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ X) (w : Δ[n + 1] ⟶ X) (v : Δ[1] ⊗ Δ[n + 1] ⟶ Y)
    (hgw : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ g = ∂Δ[n + 1].ι ≫ w)
    (hgv : g ≫ p = Δ[1] ◁ ∂Δ[n + 1].ι ≫ v)
    (hwv : w ≫ p = lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ v)
    (he : lift (𝟙 Δ[1]) (const (boundaryVertex n 0)) ≫ g = pushoutSide ≫ z) :
    ∃ l : Δ[1] ⊗ Δ[n + 1] ⟶ X, Δ[1] ◁ ∂Δ[n + 1].ι ≫ l = g ∧
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ l = w ∧ l ≫ p = v := by
  let B : SSet.{u} := (Δ[1] ⊗ Δ[1]) ⊗ Δ[n + 1]
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  obtain ⟨W, hWs, hWv⟩ := exists_square_family (z ≫ p) v (by
    rw [← reassoc_of% he, hgv, lift_whiskerLeft_assoc, const_comp]
    rfl)
  -- at the first vertex the side is the given one
  have hside : ∀ {d} (x : B.obj d) (hj : x.2 ∈ (vertexPart (n + 1) 0).obj d),
      x.1.1 ∈ (vertexPart 1 1).obj d →
        z.app d x.1 = g.app d (x.1.2, ⟨x.2, (eq_vertex hj).1⟩) := fun {d} x hj hx => by
    refine ((congrArg (z.app d) (pushoutSide_app hx)).symm.trans
      (congrArg (fun φ => φ.app d x.1.2) he).symm).trans ?_
    exact congrArg (fun j => g.app d (x.1.2, j)) ((eq_vertex hj).2 x.1.2)
  have hbottom : ∀ {d} (x : B.obj d) (hj : x.2 ∈ D.obj d), x.1.2 ∈ (vertexPart 1 0).obj d →
      g.app d (x.1.2, ⟨x.2, hj⟩) = w.app d x.2 := fun {d} x hj hx => by
    refine Eq.trans ?_ (congrArg (fun φ => φ.app d ⟨x.2, hj⟩) hgw)
    exact congrArg (fun t => g.app d (t, ⟨x.2, hj⟩)) (SSet.stdSimplex.ext _ _ fun l => hx l)
  -- the data on the first side, the first vertex, the corner and the side over the boundary
  let P₂ : B.Subcomplex := sidePart n ⊓ (vertexPart 1 0).preimage (fst _ _ ≫ snd _ _)
  let P₃ : B.Subcomplex := sidePart n ⊓ D.preimage (snd _ _)
  obtain ⟨f₁, hf₁s, hf₁₂⟩ := exists_glue (sourcePart n) P₂ (sourcePart n ⊔ P₂) le_rfl
    ((sourcePart n).ι ≫ fst _ _ ≫ z) (P₂.ι ≫ snd _ _ ≫ w) (fun d x hs h₂ => by
      rcases hs with h | h
      · exact absurd ((h₂.1 0).symm.trans (h 0)) (by decide)
      · exact (hside x h h₂.1).trans (hbottom x (eq_vertex h).1 h₂.2))
  obtain ⟨f₂, hf₂₁, hf₂₃⟩ := exists_glue (sourcePart n ⊔ P₂) P₃ (sourcePart n ⊔ P₂ ⊔ P₃) le_rfl f₁
    (Subcomplex.lift (P₃.ι ≫ snd _ _) (by rintro d _ ⟨x, rfl⟩; exact x.2.2) |>
      fun j => lift (P₃.ι ≫ fst _ _ ≫ snd _ _) j ≫ g) (fun d x h₁ h₃ => by
      rcases h₁ with hs | h₂
      · refine (hf₁s d x (Or.inl hs) hs).trans ?_
        rcases hs with h | h
        · exact absurd ((h₃.1 0).symm.trans (h 0)) (by decide)
        · exact hside x h h₃.1
      · exact (hf₁₂ d x (Or.inr h₂) h₂).trans (hbottom x h₃.2 h₂.2).symm)
  -- extend it to the span and the squares over the boundary
  let U : B.Subcomplex := squareSpan.unionProd D
  let A : B.Subcomplex := sourcePart n ⊔ P₂ ⊔ P₃
  have hAU : A ≤ U := by
    rintro d x ((h | h) | ⟨h₁, h₂⟩)
    · rcases h with h | h
      · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Or.inl h))
      · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (eq_vertex h).1)
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Or.inr h.2))
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h₂)
  have hfW : f₂ ≫ p = A.ι ≫ W := by
    ext d ⟨x, hx⟩
    rcases hx with (h | h) | h
    · refine (congrArg (p.app d) ((hf₂₁ d x _ (Or.inl h)).trans (hf₁s d x _ h))).trans ?_
      exact (congrArg (fun φ => φ.app d ⟨x, h⟩) hWs).symm
    · refine (congrArg (p.app d) ((hf₂₁ d x _ (Or.inr h)).trans (hf₁₂ d x _ h))).trans ?_
      refine Eq.trans ?_ (congrArg (fun φ => φ.app d ⟨x, h.1⟩) hWv).symm
      refine (congrArg (fun φ => φ.app d x.2) hwv).trans ?_
      exact congrArg (fun t => v.app d (t, x.2)) (SSet.stdSimplex.ext _ _ fun l => (h.2 l).symm)
    · refine (congrArg (p.app d) (hf₂₃ d x _ h)).trans ?_
      refine Eq.trans ?_ (congrArg (fun φ => φ.app d ⟨x, h.1⟩) hWv).symm
      exact congrArg (fun φ => φ.app d (x.1.2, (⟨x.2, h.2⟩ : (D : SSet.{u}).obj d))) hgv
  let A' : (U : SSet.{u}).Subcomplex := A.preimage U.ι
  have hA' : ∀ b : (U : SSet.{u}) _⦋0⦌, b ∈ A'.obj (op ⦋0⦌) := fun b => by
    obtain h | h := (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) (stdSimplex.asOrderHom b.1.1.1 0)
    · exact Or.inl (Or.inl (Or.inl fun l =>
        (congrArg _ (Subsingleton.elim (α := Fin 1) l 0)).trans h))
    · exact Or.inr ⟨fun l => (congrArg _ (Subsingleton.elim (α := Fin 1) l 0)).trans h,
        by simp [D, boundary_obj_eq_univ]⟩
  let toA : (A' : SSet.{u}) ⟶ (A : SSet.{u}) :=
    Subcomplex.lift (A'.ι ≫ U.ι) (by rintro d _ ⟨x, rfl⟩; exact x.2)
  obtain ⟨f, hf, hfp⟩ := IsInitialOver.exists_extension A' hA' (toA ≫ f₂) (U.ι ≫ W)
    (by rw [Category.assoc, hfW]; rfl)
    (fun m b _ hb => by
      have h0 : stdSimplex.asOrderHom b.1.1.1 0 = 0 := by
        by_contra h
        have hall : b.1.1.1 ∈ (vertexPart 1 1).obj _ := fun l => le_antisymm (Fin.le_last _)
          (((by decide : ∀ a : Fin 2, a ≠ 0 → a = 1) _ h).symm.le.trans
            ((stdSimplex.asOrderHom b.1.1.1).monotone (Fin.zero_le l)))
        rcases (Subcomplex.mem_unionProd_iff _ _ _).1 b.2 with hD | hS
        · exact hb (Or.inr ⟨hall, hD⟩)
        · rcases hS with hS | hS
          · exact h (hS 0)
          · exact hb (Or.inl (Or.inr ⟨hall, hS⟩))
      refine (congrArg (IsInitialOver p) ?_).mpr (h₀ (stdSimplex.asOrderHom b.1.1.2 0))
      have hs : ((U : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b).1 ∈
          (sourcePart n).obj (op ⦋0⦌) := Or.inl fun _ => h0
      refine ((hf₂₁ _ _ _ (Or.inl hs)).trans (hf₁s _ _ _ hs)).trans ?_
      exact congrArg (z.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => h0)
        (SSet.stdSimplex.ext _ _ fun _ => rfl)))
  have hfA : ∀ {d} (x : B.obj d) (hx : x ∈ A.obj d),
      f.app d ⟨x, hAU _ hx⟩ = f₂.app d ⟨x, hx⟩ := fun {d} x hx =>
    congrArg (fun φ => φ.app d ⟨⟨x, hAU _ hx⟩, hx⟩) hf
  obtain ⟨F, hF, hFp⟩ := hz.exists_extension_over hzp f (by
    ext d x
    let b : B.obj d := (x, ((const (boundaryVertex n 0) : _ ⟶ (D : SSet.{u})).app d x).1)
    have hs : b ∈ (sourcePart n).obj d := Or.inr fun _ => rfl
    exact (hfA b (Or.inl (Or.inl hs))).trans
      ((hf₂₁ d b _ (Or.inl hs)).trans (hf₁s d b _ hs))) W hfp
  have hFA : ∀ {d} (x : B.obj d) (hx : x ∈ A.obj d), F.app d x = f₂.app d ⟨x, hx⟩ :=
    fun {d} x hx => (congrArg (fun φ => φ.app d ⟨x, hAU _ hx⟩) hF).trans (hfA x hx)
  refine ⟨lift (fst _ _ ≫ pushoutSide) (snd _ _) ≫ F, ?_, ?_, ?_⟩
  · ext d ⟨t, j⟩
    let b : B.obj d := (pushoutSide.app d t, j.1)
    have h₃ : b ∈ P₃.obj d := ⟨fun _ => rfl, j.2⟩
    exact (hFA b (Or.inr h₃)).trans (hf₂₃ d b _ h₃)
  · ext d j
    let b : B.obj d := (pushoutSide.app d
      ((const (stdSimplex.obj₀Equiv.symm 0) : Δ[n + 1] ⟶ Δ[1]).app d j), j)
    have h₂ : b ∈ P₂.obj d := ⟨fun _ => rfl, fun _ => rfl⟩
    exact (hFA b (Or.inl (Or.inr h₂))).trans
      ((hf₂₁ d b _ (Or.inr h₂)).trans (hf₁₂ d b _ h₂))
  · rw [Category.assoc, hFp]
    ext d ⟨t, j⟩
    let b : B.obj d := (pushoutSide.app d t, j)
    exact congrArg (fun φ => φ.app d ⟨b, (fun _ => rfl : b ∈ (sidePart n).obj d)⟩) hWv

end CoCartesianOfPushout

open CoCartesianOfPushout in
/-- **The side of a relative pushout opposite to relatively initial corners is coCartesian.** -/
theorem isCoCartesianEdge_of_isPushoutSquare {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    {p : X ⟶ Y} [InnerFibration p] (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hz : IsInitialExtension squareSpan.ι z) (hzp : IsInitialExtension squareSpan.ι (z ≫ p))
    (h₀ : ∀ i : Fin 2, IsInitialOver p
      (z.app _ (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm i))) :
    IsCoCartesianEdge p (SSet.yonedaEquiv (pushoutSide ≫ z)) := by
  intro n σ₀ τ hσ he
  let E : SSet.{u} := Δ[1] ⊗ Δ[n + 2]
  let H : (Δ[n + 2] : SSet.{u}).Subcomplex := Λ[n + 2, 0]
  let δ : (Δ[n + 1] : SSet.{u}) ⟶ Δ[n + 2] := stdSimplex.δ 0
  -- the retraction sends a prism part into the horn
  let S₁ : E.Subcomplex := H.preimage (snd _ _) ⊔ (vertexPart 1 0).preimage (fst _ _)
  let ρ : (S₁ : SSet.{u}) ⟶ H := Subcomplex.lift (S₁.ι ≫ retraction n) (by
    rintro d _ ⟨⟨⟨t, y⟩, hx | hx⟩, rfl⟩
    · intro hu
      refine hx (Set.eq_univ_iff_forall.2 fun i => ?_)
      rcases eq_or_ne i 0 with rfl | hi
      · exact Or.inr rfl
      rcases Set.eq_univ_iff_forall.1 hu i with ⟨l, hl⟩ | hl
      · refine Or.inl ⟨l, ?_⟩
        change (if stdSimplex.asOrderHom t l = 0 ∧ stdSimplex.asOrderHom y l = 1 then 0
          else stdSimplex.asOrderHom y l) = i at hl
        split_ifs at hl with h
        · exact absurd hl.symm hi
        · exact hl
      · exact absurd hl hi
    · intro hu
      rcases Set.eq_univ_iff_forall.1 hu 1 with ⟨l, hl⟩ | hl
      · change (if stdSimplex.asOrderHom t l = 0 ∧ stdSimplex.asOrderHom y l = 1 then 0
          else stdSimplex.asOrderHom y l) = 1 at hl
        split_ifs at hl with h
        · exact absurd hl (by simp)
        · exact h ⟨hx l, hl⟩
      · exact absurd hl (by simp))
  let g₁ : (S₁ : SSet.{u}) ⟶ X := ρ ≫ σ₀
  have hg₁ : g₁ ≫ p = S₁.ι ≫ retraction n ≫ τ := by
    rw [Category.assoc, hσ, ← Category.assoc ρ, show ρ ≫ H.ι = _ from Subcomplex.lift_ι _ _,
      Category.assoc]
  have hboundary : ∀ {d} (j : (Δ[n + 1] : SSet.{u}).obj d),
      j ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj d → δ.app d j ∈ H.obj d := fun {d} j hj hu => by
    refine hj fun i => ?_
    rcases Set.eq_univ_iff_forall.1 hu i.succ with ⟨l, hl⟩ | hl
    · exact ⟨l, Fin.succ_injective _ hl⟩
    · exact absurd hl (Fin.succ_ne_zero i)
  -- the face opposite to the vertex `0`
  let j₁ : Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ (S₁ : SSet.{u}) :=
    Subcomplex.lift (Δ[1] ◁ (∂Δ[n + 1].ι ≫ δ)) (by
      rintro d _ ⟨⟨t, j⟩, rfl⟩
      exact Or.inl (hboundary j.1 j.2))
  let j₀ : (Δ[n + 1] : SSet.{u}) ⟶ (S₁ : SSet.{u}) :=
    Subcomplex.lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ Δ[1] ◁ δ) (by
      rintro d _ ⟨j, rfl⟩
      exact Or.inr fun _ => rfl)
  obtain ⟨l₁, hl₁, hl₁₀, hl₁p⟩ := exists_filler z hz hzp h₀ (j₁ ≫ g₁) (j₀ ≫ g₁)
    (Δ[1] ◁ δ ≫ retraction n ≫ τ)
    rfl
    (by rw [Category.assoc, hg₁]; rfl)
    (by rw [Category.assoc, hg₁]; rfl)
    (by
      apply SSet.yonedaEquiv.injective
      refine Eq.trans ?_ he
      refine congrArg (σ₀.app _) (Subtype.ext (SSet.stdSimplex.ext _ _ fun i => ?_))
      fin_cases i <;> rfl)
  -- glue, and fill the simplex
  let S₂ : E.Subcomplex :=
    (Subcomplex.range δ).preimage (snd _ _)
  let back : (S₂ : SSet.{u}) ⟶ Δ[1] ⊗ Δ[n + 1] :=
    S₂.ι ≫ Δ[1] ◁ stdSimplex.σ (0 : Fin (n + 2))
  have hback : ∀ {d} (x : E.obj d), x ∈ S₂.obj d →
      δ.app d ((stdSimplex.σ (0 : Fin (n + 2))).app d x.2) = x.2 := fun {d} x ⟨j, hj⟩ => by
    change _ = x.2 at hj
    rw [← hj]
    exact congrArg (δ.app d) (SSet.stdSimplex.ext _ _ fun l => Fin.predAbove_zero_succ)
  obtain ⟨G, hG₁, hG₂⟩ := exists_glue S₁ S₂ (S₁ ⊔ S₂) le_rfl g₁ (back ≫ l₁)
    (fun d x h₁ h₂ => by
      let j := (stdSimplex.σ (0 : Fin (n + 2))).app d x.2
      rcases h₁ with h | h
      · have hj : j ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj d := fun hs => h (by
          refine Set.eq_univ_iff_forall.2 fun i => ?_
          rcases eq_or_ne i 0 with rfl | hi
          · exact Or.inr rfl
          obtain ⟨l, hl⟩ := hs (i.pred hi)
          refine Or.inl ⟨l, ?_⟩
          have e := congrArg (fun y => stdSimplex.asOrderHom y l) (hback x h₂)
          exact e.symm.trans ((congrArg Fin.succ hl).trans (Fin.succ_pred i hi)))
        refine Eq.trans ?_ (congrArg (fun φ => φ.app d (x.1, ⟨j, hj⟩)) hl₁).symm
        exact congrArg (g₁.app d) (Subtype.ext (Prod.ext rfl (hback x h₂).symm))
      · refine Eq.trans ?_ ((congrArg (fun φ => φ.app d j) hl₁₀).symm.trans ?_)
        · exact congrArg (g₁.app d) (Subtype.ext
            (Prod.ext (SSet.stdSimplex.ext _ _ fun l => h l) (hback x h₂).symm))
        · exact congrArg (fun t => l₁.app d (t, j)) (SSet.stdSimplex.ext _ _ fun l => (h l).symm))
  let A : (Δ[n + 2] : SSet.{u}).Subcomplex := ∂Δ[n + 2]
  have hAS : Subcomplex.range (Δ[1] ◁ A.ι) ≤ S₁ ⊔ S₂ := by
    rintro d _ ⟨⟨t, y⟩, rfl⟩
    by_cases h : y.1 ∈ H.obj d
    · exact Or.inl (Or.inl h)
    · refine Or.inr ⟨(stdSimplex.σ (0 : Fin (n + 2))).app d y.1,
        SSet.stdSimplex.ext _ _ fun l => ?_⟩
      refine Fin.succ_predAbove_zero fun h0 => ?_
      refine y.2 fun i => ?_
      rcases eq_or_ne i 0 with rfl | hi
      · exact ⟨l, h0⟩
      rcases Set.eq_univ_iff_forall.1 (not_not.1 h) i with hl | hl
      · exact hl
      · exact absurd hl hi
  let g : Δ[1] ⊗ (A : SSet.{u}) ⟶ X := Subcomplex.lift (Δ[1] ◁ A.ι) hAS ≫ G
  have hA : ∀ b : (Δ[n + 2] : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    simp [A, boundary_obj_eq_univ]
  let i₀ : (Δ[n + 2] : SSet.{u}) ⟶ (S₁ : SSet.{u}) :=
    Subcomplex.lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)) (by
      rintro d _ ⟨y, rfl⟩
      exact Or.inr fun _ => rfl)
  obtain ⟨l, hl, -, hlp⟩ := exists_lift_homotopy_zero (p := p) A hA g (i₀ ≫ g₁)
    (retraction n ≫ τ)
    (by
      ext d y
      let x : E.obj d :=
        ((const (stdSimplex.obj₀Equiv.symm 0) : Δ[n + 2] ⟶ Δ[1]).app d y.1, y.1)
      have h₁ : x ∈ S₁.obj d := Or.inr fun _ => rfl
      exact (hG₁ d x _ h₁))
    (by
      ext d ⟨t, y⟩
      let x : E.obj d := (t, y.1)
      have hx : x ∈ (S₁ ⊔ S₂).obj d := hAS d ⟨(t, y), rfl⟩
      rcases hx with h | h
      · exact (congrArg (p.app d) (hG₁ d x _ h)).trans
          (congrArg (fun φ => φ.app d ⟨x, h⟩) hg₁)
      · refine (congrArg (p.app d) (hG₂ d x _ h)).trans ?_
        refine (congrArg (fun φ => φ.app d (back.app d ⟨x, h⟩)) hl₁p).trans ?_
        exact congrArg (fun y' => τ.app d ((retraction n).app d (t, y'))) (hback x h))
    (by rw [Category.assoc, hg₁]; rfl)
    (fun m b _ hb => by
      have hs : Function.Surjective (stdSimplex.asOrderHom b) := by
        by_contra h
        exact hb h
      obtain ⟨i, hi⟩ := hs 0
      have h0 : stdSimplex.asOrderHom b 0 = 0 :=
        le_antisymm (((stdSimplex.asOrderHom b).monotone (Fin.zero_le i)).trans hi.le)
          (Fin.zero_le _)
      refine (congrArg (fun φ => IsCoCartesianEdge p (SSet.yonedaEquiv φ))
        (show _ = const (σ₀.app _ (horn.const n 0 0 (op ⦋0⦌))) from ?_)).mpr ?_
      · ext d t
        let b' := (Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b
        let x : E.obj d := (t, ((const b' : Δ[1] ⟶ Δ[n + 2])).app d t)
        have h₁ : x ∈ S₁.obj d := Or.inl fun hu => by
          rcases Set.eq_univ_iff_forall.1 hu 1 with ⟨l, hl⟩ | hl
          · exact absurd (hl.symm.trans h0) (by simp)
          · exact absurd hl (by simp)
        refine (hG₁ d x _ h₁).trans ?_
        refine Eq.trans ?_ (NatTrans.naturality_apply σ₀ _ _)
        refine congrArg (σ₀.app d) (Subtype.ext (SSet.stdSimplex.ext _ _ fun l => ?_))
        change (if stdSimplex.asOrderHom t l = 0 ∧ stdSimplex.asOrderHom b 0 = 1 then 0
          else stdSimplex.asOrderHom b 0) = 0
        rw [h0, ite_self]
      · rw [SSet.yonedaEquiv_const_one]
        exact isCoCartesianEdge_σ inferInstance _)
  refine ⟨lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l, ?_, ?_⟩
  · ext d y
    have hy : y.1 ∈ A.obj d := fun hs =>
      y.2 (Set.eq_univ_iff_forall.2 fun i => Or.inl (hs i))
    let t := (const (stdSimplex.obj₀Equiv.symm 1) : Δ[n + 2] ⟶ Δ[1]).app d y.1
    let x : E.obj d := (t, y.1)
    refine (congrArg (fun φ => φ.app d (t, ⟨y.1, hy⟩)) hl).trans ?_
    refine (hG₁ d x _ (Or.inl y.2)).trans ?_
    exact congrArg (σ₀.app d) (Subtype.ext (SSet.stdSimplex.ext _ _ fun l =>
      (retraction_app t y.1 l).trans (if_neg fun h => Fin.zero_ne_one.symm h.1)))
  · rw [Category.assoc, hlp]
    refine Eq.trans ?_ (Category.id_comp τ)
    rw [← Category.assoc]
    congr 1
    ext d y
    exact SSet.stdSimplex.ext _ _ fun l =>
      (retraction_app ((const (stdSimplex.obj₀Equiv.symm 1) : Δ[n + 2] ⟶ Δ[1]).app d y) y l).trans
        (if_neg fun h => Fin.zero_ne_one.symm h.1)

end InfinityCat
