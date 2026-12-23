import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.IntervalHomotopy
import Canon.Lemmas.InfinityCat.KanExtension.Cone
import Canon.Lemmas.InfinityCat.KanExtension.GlueFamily

/-!
# Colimit cones move along coCartesian homotopies

Let `p : X ⟶ S` be an inner fibration and `H` a homotopy of cones on `K` all whose edges are
coCartesian.  A filler of a problem at the start of `H` moves to the end along `H`; over a
coCartesian fibration a filler at the end moves back to the start when the edge of the base at the
last vertex only has invertible coCartesian lifts (Lurie, *Higher topos theory*,
Proposition 4.3.1.9).

## Main results

* `InfinityCat.NerveCone.IsColimitOver.atEnd_one`: the end of a coCartesian homotopy from a
  colimit cone is a colimit cone.
* `InfinityCat.NerveCone.exists_extension_of_homotopy`: a problem is solved by transport to the
  end of a homotopy in the base.
-/

universe v u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.NerveCone

variable {K : Type u} [Category.{v} K] {r : ℕ}

/-- The vertex `j` of the right part of `K ⋆ [r]`. -/
abbrev rightVertex (K : Type u) [Category.{v} K] (r : ℕ) (j : Fin (r + 1)) :
    (nerve (Join K (Fin (r + 1)))) _⦋0⦌ :=
  nerveEquiv.symm (.right j)

/-- The functor that collapses the right part of `K ⋆ [r]` to one vertex. -/
def collapse (K : Type u) [Category.{v} K] (r : ℕ) : Join K (Fin (r + 1)) ⥤ Join K (Fin 1) :=
  Join.mapPair (𝟭 K) ((Functor.const _).obj 0)

/-- Collapsing retracts the cone at the vertex `0`. -/
theorem inclZero_comp_collapse (K : Type u) [Category.{v} K] (r : ℕ) :
    inclZero K r ⋙ collapse K r = 𝟭 (Join K (Fin 1)) := by
  refine CategoryTheory.Functor.hext (fun a ↦ ?_) fun a b f ↦ ?_
  · rcases a with a | a
    · rfl
    · obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
  · cases f with
    | left a b g => rfl
    | right a b g =>
      obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : g = 𝟙 0 := Subsingleton.elim _ _
      rfl
    | edge c d =>
      obtain rfl : d = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl

/-- The functor that collapses the right part fixes the chains with right part at the vertex `0`. -/
theorem comp_collapse_inclZero {d : ℕ} (x : ComposableArrows (Join K (Fin (r + 1))) d)
    (h : ∀ i j, x.obj i = .right j → j = 0) : x ⋙ collapse K r ⋙ inclZero K r = x := by
  have hobj : ∀ i, (inclZero K r).obj ((collapse K r).obj (x.obj i)) = x.obj i := fun i ↦ by
    rcases hi : x.obj i with a | j
    · rfl
    · obtain rfl := h i j hi
      rfl
  have hmap : ∀ {a b : Join K (Fin (r + 1))} (f : a ⟶ b), (∀ j, a = .right j → j = 0) →
      (∀ j, b = .right j → j = 0) → HEq ((inclZero K r).map ((collapse K r).map f)) f := by
    intro a b f ha hb
    cases f with
    | left a b g => rfl
    | right a b g =>
      obtain rfl := ha a rfl
      obtain rfl := hb b rfl
      obtain rfl : g = 𝟙 0 := Subsingleton.elim _ _
      rfl
    | edge c e =>
      obtain rfl := hb e rfl
      rfl
  exact CategoryTheory.Functor.hext hobj fun i i' g ↦ hmap (x.map g) (h i) (h i')

/-- A chain outside the rim ends at the last vertex. -/
theorem obj_last_of_not_mem_rim {d : ℕ} {x : (nerve (Join K (Fin (r + 1)))) _⦋d⦌}
    (hx : x ∉ (rim K r).obj _) : x.obj (Fin.last d) = .right (Fin.last r) := by
  obtain ⟨i, hi⟩ : ∃ i, x.obj i = .right (Fin.last r) := by
    by_contra h
    exact hx ⟨Fin.last r, fun i hi ↦ h ⟨i, hi⟩⟩
  have f : x.obj i ⟶ x.obj (Fin.last d) := x.map (homOfLE (Fin.le_last i))
  rw [hi] at f
  generalize x.obj (Fin.last d) = z at f ⊢
  rcases z with a | j
  · exact (Join.false_of_right_to_left f).elim
  · exact congrArg Join.right (le_antisymm (Fin.le_last j) (leOfHom f.down))

/-- A chain outside the rim starts in the left part or at the vertex `0`. -/
theorem eq_zero_of_not_mem_rim {d : ℕ} {x : (nerve (Join K (Fin (r + 1)))) _⦋d⦌}
    (hx : x ∉ (rim K r).obj _) (j : Fin (r + 1)) (hj : x.obj 0 = .right j) : j = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, x.obj i = .right 0 := by
    by_contra h
    exact hx ⟨0, fun i hi ↦ h ⟨i, hi⟩⟩
  have f : x.obj 0 ⟶ x.obj i := x.map (homOfLE (Fin.zero_le i))
  rw [hi, hj] at f
  exact le_antisymm (leOfHom f.down) (Fin.zero_le j)

/-- A chain in the range of the cone at the vertex `0`. -/
theorem exists_nerveMap_inclZero_eq {d : ℕ} (x : (nerve (Join K (Fin (r + 1)))) _⦋d⦌)
    (h : ∀ i j, x.obj i = .right j → j = 0) :
    (nerveMap (inclZero K r)).app (op ⦋d⦌) ((nerveMap (collapse K r)).app (op ⦋d⦌) x) = x :=
  comp_collapse_inclZero x h

/-- The cone at the vertex `0` in the rim is a split monomorphism. -/
theorem toRim_comp_collapse (K : Type u) [Category.{v} K] (r : ℕ) :
    toRim (K := K) r ≫ (rim K (r + 1)).ι ≫ nerveMap (collapse K (r + 1)) = 𝟙 _ := by
  ext d x
  exact congrArg (fun F : Join K (Fin 1) ⥤ Join K (Fin 1) ↦ (nerveMap F).app d x)
    (inclZero_comp_collapse K (r + 1))

instance : Mono (toRim (K := K) r) :=
  (SplitMono.mk _ (toRim_comp_collapse K r)).mono

/-- Every vertex lies in the rim. -/
theorem vertex_mem_rim (b : (nerve (Join K (Fin (r + 2)))) _⦋0⦌) :
    b ∈ (rim K (r + 1)).obj (op ⦋0⦌) := by
  rcases hb : b.obj 0 with a | j
  · refine ⟨0, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact absurd (hb.symm.trans hi) nofun
  · obtain ⟨l, hl⟩ := exists_ne j
    refine ⟨l, fun i hi ↦ hl ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (Join.right.inj (hb.symm.trans hi)).symm

/-- The vertex of a chain at a position, as a vertex of the nerve. -/
theorem map_const_eq {d : ℕ} {x : (nerve (Join K (Fin (r + 1)))) _⦋d⦌} {i : Fin (d + 1)}
    {z : Join K (Fin (r + 1))} (h : x.obj i = z) :
    (nerve (Join K (Fin (r + 1)))).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x =
      nerveEquiv.symm z :=
  ComposableArrows.ext₀ h

variable {X S : SSet.{max u v}} {p : X ⟶ S}

/-- A component of the restriction of a map of two variables. -/
theorem component_comp {Z Z' Y : SSet.{w}} (φ : Δ[1] ⊗ Z' ⟶ Y) (f : Z ⟶ Z') (z : Z _⦋0⦌) :
    component (Δ[1] ◁ f ≫ φ) z = component φ (f.app _ z) := by
  refine congrArg SSet.yonedaEquiv ?_
  rw [lift_whiskerLeft_assoc, const_comp]

/-- The edge at the vertex `0` of a homotopy of cones. -/
theorem component_eq_of_obj_eq_zero {H : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ X}
    {l : Δ[1] ⊗ (rim K (r + 1) : SSet.{max u v}) ⟶ X} (hl : Δ[1] ◁ toRim r ≫ l = H)
    (v : (rim K (r + 1) : SSet.{max u v}) _⦋0⦌) (hv : ∀ j, v.1.obj 0 = .right j → j = 0) :
    component l v = component H ((nerveMap (collapse K (r + 1))).app _ v.1) := by
  rw [← hl, component_comp]
  refine congrArg (component l) (Subtype.ext ?_)
  exact (exists_nerveMap_inclZero_eq v.1 fun i j hi ↦ hv j (by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hi)).symm

/-- **The end of a coCartesian homotopy from a colimit cone is a colimit cone**, when the
homotopy extends in the base over every family of cones that starts at its end, constantly at
the new vertices (Lurie, *Higher topos theory*, Proposition 4.3.1.9). -/
theorem IsColimitOver.atEnd_one [InnerFibration p] [Quasicategory S]
    {H : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ X} (hF : IsColimitOver p (atEnd 0 H))
    (hH : ∀ v, IsCoCartesianEdge p (component H v))
    (hW : ∀ (r : ℕ) (w : nerve (Join K (Fin (r + 2))) ⟶ S),
      nerveMap (inclZero K (r + 1)) ≫ w = atEnd 1 H ≫ p →
        ∃ W : Δ[1] ⊗ nerve (Join K (Fin (r + 2))) ⟶ S,
          atEnd 1 W = w ∧ Δ[1] ◁ nerveMap (inclZero K (r + 1)) ≫ W = H ≫ p ∧
            ∀ j : Fin (r + 1), component W (rightVertex K (r + 1) j.succ) =
              S.σ 0 (w.app _ (rightVertex K (r + 1) j.succ))) :
    IsColimitOver p (atEnd 1 H) := by
  intro r f₁ w hfw hf
  have hw : nerveMap (inclZero K (r + 1)) ≫ w = atEnd 1 H ≫ p := by
    rw [← hf, Category.assoc, hfw]
    rfl
  obtain ⟨W, hW₁, hWH, hWc⟩ := hW r w hw
  let R : SSet.{max u v} := (rim K (r + 1) : SSet.{max u v})
  let v (j : Fin (r + 1)) : R _⦋0⦌ := ⟨rightVertex K (r + 1) j.succ, vertex_mem_rim _⟩
  -- the homotopy on the cone and at the new vertices
  let A₀ : (Δ[1] ⊗ R : SSet.{max u v}).Subcomplex := Subcomplex.range (Δ[1] ◁ toRim r)
  have hA₀ : ∀ d (y : (Δ[1] ⊗ R : SSet.{max u v}).obj d), y ∈ A₀.obj d →
      (toRim r).app d ((nerveMap (collapse K (r + 1))).app d y.2.1) = y.2 := by
    rintro d _ ⟨⟨s, x⟩, rfl⟩
    exact congrArg ((toRim r).app d) (congrArg (fun φ : nerve (Join K (Fin 1)) ⟶ _ ↦ φ.app d x)
      (toRim_comp_collapse K r))
  obtain ⟨F, hF₀, hFc, hFp⟩ := exists_glue_family A₀
    (fun j ↦ lift (𝟙 Δ[1]) (const (v j)))
    (A₀.ι ≫ Δ[1] ◁ ((rim K (r + 1)).ι ≫ nerveMap (collapse K (r + 1))) ≫ H)
    (fun j ↦ const (f₁.app _ (v j))) p (Δ[1] ◁ (rim K (r + 1)).ι ≫ W)
    (by
      ext d ⟨⟨s, y⟩, hy⟩
      refine (congrArg (fun φ : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ S ↦
        φ.app d (s, (nerveMap (collapse K (r + 1))).app d y.1)) hWH).symm.trans ?_
      exact congrArg (fun z : (rim K (r + 1) : SSet.{max u v}).obj d ↦ W.app d (s, z.1)) (hA₀ d _ hy))
    (fun j ↦ by
      apply SSet.yonedaEquiv.injective
      rw [const_comp, lift_whiskerLeft_assoc, const_comp]
      refine Eq.trans ?_ (hWc j).symm
      rw [show p.app _ (f₁.app _ (v j)) = w.app _ (rightVertex K (r + 1) j.succ) from
        congrArg (fun φ : R ⟶ S ↦ φ.app _ (v j)) hfw]
      exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ S.map θ.op _) (Subsingleton.elim _ _))
    (fun j d y hy ↦ by
      have h := congrArg (fun z : R.obj d ↦ z.1.obj 0) (hA₀ d _ hy)
      change (inclZero K (r + 1)).obj ((collapse K (r + 1)).obj (.right j.succ)) =
        .right j.succ at h
      exact absurd (Join.right.inj h).symm (Fin.succ_ne_zero j))
    (fun i i' d y y' _ h ↦ by
      obtain ⟨rfl, h₂⟩ := Prod.ext_iff.1 h
      obtain rfl : i = i' :=
        Fin.succ_injective _ (Join.right.inj (congrArg (fun z : R.obj d ↦ z.1.obj 0) h₂))
      rfl)
  let A : R.Subcomplex := Subcomplex.range (toRim r) ⊔
    ⨆ j, Subcomplex.range (const (v j) : (Δ[0] : SSet.{max u v}) ⟶ R)
  have hAT : ∀ d (y : (Δ[1] : SSet.{max u v}).obj d × (A : SSet.{max u v}).obj d),
      ((y.1, y.2.1) : (Δ[1] ⊗ R : SSet.{max u v}).obj d) ∈
        (A₀ ⊔ ⨆ j, Subcomplex.range (lift (𝟙 Δ[1]) (const (v j)))).obj d := by
    rintro d ⟨s, z, hz | hz⟩
    · obtain ⟨x, rfl⟩ := hz
      exact Or.inl ⟨(s, x), rfl⟩
    · simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hz
      obtain ⟨j, _, rfl⟩ := hz
      exact Or.inr (le_iSup (fun j ↦ Subcomplex.range (lift (𝟙 Δ[1]) (const (v j)))) j d ⟨s, rfl⟩)
  let g : Δ[1] ⊗ (A : SSet.{max u v}) ⟶ X := Subcomplex.lift (Δ[1] ◁ A.ι) (by
    rintro d _ ⟨y, rfl⟩
    exact hAT d y) ≫ F
  have hg₀ : ∀ d s (x : (nerve (Join K (Fin 1))).obj d),
      g.app d (s, ⟨(toRim r).app d x, Or.inl ⟨x, rfl⟩⟩) = H.app d (s, x) := fun d s x ↦ by
    refine (congrArg (fun φ : (A₀ : SSet.{max u v}) ⟶ X ↦
      φ.app d ⟨(s, (toRim r).app d x), ⟨(s, x), rfl⟩⟩) hF₀).trans ?_
    exact congrArg (fun z ↦ H.app d (s, z))
      (congrArg (fun φ : nerve (Join K (Fin 1)) ⟶ _ ↦ φ.app d x) (toRim_comp_collapse K r))
  have hgc : ∀ j d s (t : (Δ[0] : SSet.{max u v}).obj d) hz,
      g.app d (s, ⟨(const (v j) : (Δ[0] : SSet.{max u v}) ⟶ R).app d t, hz⟩) =
        X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (f₁.app _ (v j)) := fun j d s t hz ↦
    congrArg (fun φ : (Δ[1] : SSet.{max u v}) ⟶ X ↦ φ.app d s) (hFc j)
  have hvert : ∀ b : R _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b ↦ by
    by_cases hb : ∀ i j, b.1.obj i = .right j → j = 0
    · exact Or.inl ⟨(nerveMap (collapse K (r + 1))).app _ b.1,
        Subtype.ext (exists_nerveMap_inclZero_eq b.1 hb)⟩
    · push Not at hb
      obtain ⟨i, j, hij, hj⟩ := hb
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      refine Or.inr ?_
      simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
      exact ⟨j, stdSimplex.obj₀Equiv.symm 0, Subtype.ext (ComposableArrows.ext₀ hij.symm)⟩
  obtain ⟨l₁, hl₁g, hl₁f, hl₁W⟩ := exists_lift_homotopy_one (p := p) A hvert g f₁
    (Δ[1] ◁ (rim K (r + 1)).ι ≫ W)
    (by
      ext d ⟨z, hz | hz⟩
      · obtain ⟨x, rfl⟩ := hz
        exact (hg₀ d _ x).trans
          (congrArg (fun φ : nerve (Join K (Fin 1)) ⟶ X ↦ φ.app d x) hf).symm
      · simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hz
        obtain ⟨j, t, rfl⟩ := hz
        exact (hgc j d _ t _).trans (NatTrans.naturality_apply f₁ _ (v j)).symm)
    (by
      ext d y
      exact congrArg (fun φ ↦ φ.app d ⟨(y.1, y.2.1), hAT d y⟩) hFp)
    (by
      ext d z
      exact (congrArg (fun φ : R ⟶ S ↦ φ.app d z) hfw).trans
        (congrArg (fun φ : nerve (Join K (Fin (r + 2))) ⟶ S ↦ φ.app d z.1) hW₁).symm)
    (fun n b _ hb ↦ by
      obtain ⟨j, hj⟩ : ∃ j : Fin (r + 1), b.1.obj (Fin.last (n + 1)) = .right j.succ := by
        by_contra h
        refine hb (Or.inl ⟨(nerveMap (collapse K (r + 1))).app _ b.1,
          Subtype.ext (exists_nerveMap_inclZero_eq b.1 fun i j hi ↦ ?_)⟩)
        have f : b.1.obj i ⟶ b.1.obj (Fin.last (n + 1)) := b.1.map (homOfLE (Fin.le_last i))
        rw [hi] at f
        rcases hz : b.1.obj (Fin.last (n + 1)) with a | l <;> rw [hz] at f
        · exact (Join.false_of_right_to_left f).elim
        · refine le_antisymm ((leOfHom f.down).trans ?_) (Fin.zero_le j)
          by_contra hl
          obtain ⟨l', rfl⟩ := Fin.exists_succ_eq.2 (fun e ↦ hl (e ▸ le_rfl))
          exact h ⟨l', hz⟩
      refine ⟨(Edge.InvStruct.invStructId (f₁.app _ (v j))).ofEq ?_⟩
      have e : R.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b = v j :=
        Subtype.ext (map_const_eq hj)
      refine Eq.trans ?_ (congrArg (component g)
        (Subtype.ext e.symm : (⟨v j, hvert _⟩ : (A : SSet.{max u v}) _⦋0⦌) = ⟨_, hvert _⟩))
      refine Eq.trans ?_ (hgc j (op ⦋1⦌) _ ((Δ[0] : SSet.{max u v}).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0)) _).symm
      exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ X.map θ.op _) (Subsingleton.elim _ _))
  have hl₁H : Δ[1] ◁ toRim r ≫ l₁ = H := by
    ext d ⟨s, x⟩
    exact (congrArg (fun φ : Δ[1] ⊗ (A : SSet.{max u v}) ⟶ X ↦
      φ.app d (s, ⟨(toRim r).app d x, Or.inl ⟨x, rfl⟩⟩)) hl₁g).trans (hg₀ d s x)
  obtain ⟨G₀, hG₀, hG₀w⟩ := hF r (atEnd 0 l₁) (atEnd 0 W)
    (by rw [Category.assoc, hl₁W]; rfl) (by rw [← atEnd_whiskerLeft, hl₁H])
  obtain ⟨l, hl, -, hlW⟩ := exists_lift_homotopy_zero (p := p) (rim K (r + 1))
    vertex_mem_rim l₁ G₀ W hG₀.symm hl₁W hG₀w (fun n b _ hb ↦ by
      exact Eq.mpr (congrArg (IsCoCartesianEdge p) (component_eq_of_obj_eq_zero hl₁H
        ⟨_, vertex_mem_rim _⟩ fun j hj ↦ eq_zero_of_not_mem_rim hb j hj)) (hH _))
  refine ⟨atEnd 1 l, ?_, by rw [Category.assoc, hlW]; exact hW₁⟩
  rw [← atEnd_whiskerLeft, hl]
  exact hl₁f

/-- **A problem is solved at the end of a homotopy in the base.**  Over a coCartesian fibration a
family of cones over a rim is transported along the homotopy, filled there and pulled back, if
the coCartesian lifts of the edge of the base at the last vertex are invertible. -/
theorem exists_extension_of_homotopy (hp : IsCoCartesianFibration p) [Quasicategory S]
    {H : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ X} (hH : ∀ v, IsCoCartesianEdge p (component H v))
    (f : (rim K (r + 1) : SSet.{max u v}) ⟶ X) (w : nerve (Join K (Fin (r + 2))) ⟶ S)
    (hfw : f ≫ p = (rim K (r + 1)).ι ≫ w) (hf : toRim r ≫ f = atEnd 0 H)
    (W : Δ[1] ⊗ nerve (Join K (Fin (r + 2))) ⟶ S) (hW₀ : atEnd 0 W = w)
    (hWH : Δ[1] ◁ nerveMap (inclZero K (r + 1)) ≫ W = H ≫ p)
    (hlast : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e →
      p.app _ e = component W (rightVertex K (r + 1) (Fin.last _)) →
        Nonempty (Edge.mk' e).InvStruct)
    (hfill : ∀ f₁ : (rim K (r + 1) : SSet.{max u v}) ⟶ X, f₁ ≫ p = (rim K (r + 1)).ι ≫ atEnd 1 W →
      toRim r ≫ f₁ = atEnd 1 H →
        ∃ G, (rim K (r + 1)).ι ≫ G = f₁ ∧ G ≫ p = atEnd 1 W) :
    ∃ G, (rim K (r + 1)).ι ≫ G = f ∧ G ≫ p = w := by
  have := hp.1
  obtain ⟨l, hlW, hlH, hl₀, hledge⟩ := hp.exists_transport_of_mono (toRim r) f
    (Δ[1] ◁ (rim K (r + 1)).ι ≫ W) H
    (by rw [hfw, ← hW₀, ← atEnd_whiskerLeft]) (by rw [← hWH]; rfl) hf.symm hH
  obtain ⟨G₁, hG₁, hG₁w⟩ := hfill (atEnd 1 l) (by rw [Category.assoc, hlW]; rfl)
    (by rw [← atEnd_whiskerLeft, hlH])
  obtain ⟨L, hL, -, hLW⟩ := exists_lift_homotopy_one (p := p) (rim K (r + 1)) vertex_mem_rim
    l G₁ W hG₁.symm hlW hG₁w (fun n b _ hb ↦ hlast _ (hledge _) (by
      refine (congrArg (fun φ ↦ component φ _) hlW).trans ?_
      refine (component_comp W (rim K (r + 1)).ι _).trans ?_
      exact congrArg (component W) (map_const_eq (obj_last_of_not_mem_rim hb))))
  refine ⟨atEnd 0 L, ?_, by rw [Category.assoc, hLW]; exact hW₀⟩
  rw [← atEnd_whiskerLeft, hL]
  exact hl₀

end InfinityCat.NerveCone
