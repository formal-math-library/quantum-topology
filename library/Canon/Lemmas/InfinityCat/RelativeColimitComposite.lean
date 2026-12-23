import Canon.Lemmas.InfinityCat.RelativeCones
import Canon.Lemmas.InfinityCat.RelativelyInitial
import Canon.Lemmas.InfinityCat.ConeExtension

/-!
# Relative colimits along a composite

Let `p : X ⟶ B` be an inner fibration over a quasicategory and `π : B ⟶ S` a map.  A cone in `X`
over `B` that is a colimit relative to `p ≫ π` and whose image in `B` is a colimit relative to `π`
is a colimit relative to `p` (Lurie, *Higher topos theory*, Proposition 4.3.1.5 (2)).  A boundary
of cones is filled over `S`; the image of the filler in `B` is homotopic to the given one relative
to the boundary, and the filler is moved along that homotopy.

## Main results

* `InfinityCat.IsInitialOver.exists_homotopy`: two fillers of a boundary are homotopic relative
  to it.
* `InfinityCat.relativeCones.exists_lift_of_homotopy`: cones move back along a homotopy in the
  base.
* `InfinityCat.relativeCones.isInitialOver_toDiagrams_comp`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- **Two fillers of a boundary starting at an initial vertex are homotopic** relative to it and
over the base. -/
theorem IsInitialOver.exists_homotopy {Z W : SSet.{u}} {π : Z ⟶ W} {n : ℕ}
    {u₀ u₁ : Δ[n + 1] ⟶ Z} (hY : ∂Δ[n + 1].ι ≫ u₀ = ∂Δ[n + 1].ι ≫ u₁)
    (hπ : u₁ ≫ π = u₀ ≫ π)
    (h : IsInitialOver π (u₀.app _ (boundaryVertex n 0).1)) :
    ∃ F : Δ[n + 1] ⊗ Δ[1] ⟶ Z, ι₀ ≫ F = u₀ ∧ ι₁ ≫ F = u₁ ∧
      ∂Δ[n + 1].ι ▷ Δ[1] ≫ F = fst _ _ ≫ ∂Δ[n + 1].ι ≫ u₀ ∧ F ≫ π = fst _ _ ≫ u₀ ≫ π := by
  let Y : SSet.{u} := (∂Δ[n + 1] : SSet.{u})
  let R : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    cylinderRim (∂Δ[n + 1] : Subcomplex.{u} _)
  obtain ⟨g, hg₀, hg₁, hgY⟩ := exists_homotopyOnEnds (∂Δ[n + 1] : Subcomplex.{u} _)
    (snd _ _ ≫ fst Y Δ[1] ≫ ∂Δ[n + 1].ι ≫ u₀) (snd _ _ ≫ u₀) (snd _ _ ≫ u₁)
    (fun d s b => rfl)
    (fun d s b => congrArg (fun φ : Y ⟶ Z => φ.app d b) hY)
  let f : (R : SSet.{u}) ⟶ Z := lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ g
  have hcases : ∀ {d} (y : (R : SSet.{u}).obj d),
      (∃ (b : (Δ[n + 1] : SSet.{u}).obj d) (i : Fin 2),
          y = ⟨(b, endSimplex d i), end_mem_cylinderRim _ d b i⟩) ∨
        ∃ (b : Y.obj d) (r : (Δ[1] : SSet.{u}).obj d),
          y = ⟨(b.1, r), mem_cylinderRim _ b.2 r⟩ := fun {d} y => by
    rcases (Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2 with h | h
    · obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
      exact Or.inl ⟨y.1.1, i, Subtype.ext (Prod.ext rfl hi)⟩
    · exact Or.inr ⟨⟨y.1.1, h⟩, y.1.2, rfl⟩
  obtain ⟨F, hF, hFπ⟩ := IsInitialOver.exists_extension R (mem_cylinderRim_zero _) f
    (fst _ _ ≫ u₀ ≫ π)
    (by
      ext d y
      rcases hcases y with ⟨b, i, rfl⟩ | ⟨b, r, rfl⟩
      · fin_cases i
        · exact congrArg (π.app d) (hg₀ d _ b)
        · exact (congrArg (π.app d) (hg₁ d _ b)).trans
            (congrArg (fun φ : Δ[n + 1] ⟶ W => φ.app d b) hπ)
      · exact congrArg (π.app d) (hgY d _ b r))
    (fun m b _ hb => by
      obtain ⟨h0, -, hbY⟩ := ends_of_not_mem_cylinderRim hb
      have hs : Function.Surjective (stdSimplex.asOrderHom b.1) := by
        by_contra h
        exact hbY h
      obtain ⟨j, hj⟩ := hs 0
      have hb₀ : (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b.1 =
          (boundaryVertex.{u} n 0).1 := stdSimplex.ext _ _ fun i => le_antisymm
        (((stdSimplex.asOrderHom b.1).monotone (Fin.zero_le j)).trans hj.le) (Fin.zero_le _)
      refine (congrArg (IsInitialOver π) ?_).mpr h
      refine Eq.trans (congrArg (f.app _) ?_)
        (hg₀ (op ⦋0⦌) ((const (stdSimplex.obj₀Equiv.symm 0) : (R : SSet.{u}) ⟶ Δ[1]).app _
          ⟨_, end_mem_cylinderRim _ _ (boundaryVertex n 0).1 0⟩) (boundaryVertex n 0).1)
      exact Subtype.ext (Prod.ext hb₀ (stdSimplex.ext _ _ fun _ => h0)))
  have hF' : ∀ {d} (y : (R : SSet.{u}).obj d), F.app d y.1 = f.app d y := fun {d} y =>
    congrArg (fun φ : (R : SSet.{u}) ⟶ Z => φ.app d y) hF
  refine ⟨F, ?_, ?_, ?_, hFπ⟩
  · ext d y
    exact (hF' ⟨(y, endSimplex d 0), end_mem_cylinderRim _ d y 0⟩).trans (hg₀ d _ y)
  · ext d y
    exact (hF' ⟨(y, endSimplex d 1), end_mem_cylinderRim _ d y 1⟩).trans (hg₁ d _ y)
  · ext d ⟨y, r⟩
    exact (hF' ⟨(y.1, r), mem_cylinderRim _ y.2 r⟩).trans (hgY d _ y r)

namespace relativeCones

variable {X B S L : SSet.{u}} {p : X ⟶ B} {π : B ⟶ S}

/-- **Cones move back along a homotopy in the base.**  A family of cones over a simplex and a
homotopy in the base from a given image to the image of the family, constant on the boundary and
on the diagrams, give a family of cones with the given image and the same boundary. -/
theorem exists_lift_of_homotopy [InnerFibration p] [Quasicategory B] {n : ℕ}
    (G₂ : (L ⊗ Δ[n + 1]) ⊗ Δ[1] ⟶ X) (e₂ : Δ[n + 1] ⟶ X) (h₂ : ι₁ ≫ G₂ = snd L _ ≫ e₂)
    (v : Δ[n + 1] ⟶ B) (hap : ι₀ ≫ G₂ ≫ p = snd L _ ≫ v)
    (Hc : (L ⊗ (Δ[n + 1] ⊗ Δ[1])) ⊗ Δ[1] ⟶ B) (He : Δ[n + 1] ⊗ Δ[1] ⟶ B)
    (hc₀ : (L ◁ ι₀) ▷ Δ[1] ≫ Hc = fst _ _ ≫ snd L _ ≫ v)
    (hc₁ : (L ◁ ι₁) ▷ Δ[1] ≫ Hc = G₂ ≫ p)
    (hcY : (L ◁ ∂Δ[n + 1].ι ▷ Δ[1]) ▷ Δ[1] ≫ Hc =
      fst _ _ ≫ snd L _ ≫ fst _ Δ[1] ≫ ∂Δ[n + 1].ι ≫ v)
    (hd₀ : ι₀ ≫ Hc = snd L _ ≫ fst _ _ ≫ v) (hd₁ : ι₁ ≫ Hc = snd L _ ≫ He)
    (he₀ : ι₀ ≫ He = v) (he₁ : ι₁ ≫ He = e₂ ≫ p)
    (heY : ∂Δ[n + 1].ι ▷ Δ[1] ≫ He = fst _ _ ≫ ∂Δ[n + 1].ι ≫ v) :
    ∃ c : Δ[n + 1] ⟶ relativeCones p L,
      (L ◁ ∂Δ[n + 1].ι) ▷ Δ[1] ≫ cone c = (L ◁ ∂Δ[n + 1].ι) ▷ Δ[1] ≫ G₂ ∧
      ∂Δ[n + 1].ι ≫ apex c = ∂Δ[n + 1].ι ≫ e₂ ∧ ι₀ ≫ cone c = ι₀ ≫ G₂ ∧
      apex c ≫ p = v := by
  let Y : SSet.{u} := (∂Δ[n + 1] : SSet.{u})
  let e : Y ⟶ X := ∂Δ[n + 1].ι ≫ e₂
  let a : L ⊗ Δ[n + 1] ⟶ X := ι₀ ≫ G₂
  have hdeg : ∀ (x : X _⦋0⦌) (φ : Δ[1] ⟶ X), φ = const x →
      Nonempty (Edge.mk' (SSet.yonedaEquiv φ)).InvStruct := fun x φ hφ => by
    subst hφ
    refine ⟨(Edge.InvStruct.invStructId x).ofEq ?_⟩
    exact congrArg (fun ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => X.map ψ.op x)
      (SimplexCategory.eq_const_to_zero _)
  have hev : ∀ d (y : Y.obj d), p.app d (e.app d y) = v.app d y.1 := fun d y =>
    (congrArg (fun φ : Δ[n + 1] ⟶ B => φ.app d y.1) he₁).symm.trans
      (congrArg (fun φ : Y ⊗ Δ[1] ⟶ B => φ.app d (y, endSimplex d 1)) heY)
  obtain ⟨W, hWY, hW₁, hWp⟩ := exists_lift_homotopy_one (p := p)
    (∂Δ[n + 1] : Subcomplex.{u} _) (fun b => by
      rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]; exact Set.mem_univ b)
    (snd Δ[1] Y ≫ e) e₂ (lift (snd _ _) (fst _ _) ≫ He)
    (by rw [lift_snd_assoc, Category.id_comp])
    (by
      ext d ⟨r, y⟩
      exact (hev d y).trans
        (congrArg (fun φ : Y ⊗ Δ[1] ⟶ B => φ.app d (y, r)) heY).symm)
    (by rw [← Category.assoc, comp_lift, lift_fst, lift_snd]; exact he₁.symm)
    (fun m b _ _ => hdeg _ _ (by
      rw [lift_snd_assoc]
      exact const_comp _ _))
  have hW : ∀ d r (y : Y.obj d), W.app d (r, y.1) = e.app d y := fun d r y =>
    congrArg (fun φ : Δ[1] ⊗ Y ⟶ X => φ.app d (r, y)) hWY
  let T : (L ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[n + 1] : Subcomplex.{u} _).preimage (snd L Δ[n + 1])
  obtain ⟨k, hk₀, hk₁, hkT⟩ := exists_homotopyOnEnds T (snd _ _ ≫ (T.ι ▷ Δ[1]) ≫ G₂)
    (snd _ _ ≫ a) (Δ[1] ◁ snd L Δ[n + 1] ≫ W)
    (fun d r b => rfl)
    (fun d r b => (congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ X => φ.app d b.1) h₂).trans
      (hW d r ⟨b.1.2, b.2⟩).symm)
  have hcases : ∀ {d} (y : (cylinderRim T : SSet.{u}).obj d),
      (∃ (b : (L ⊗ Δ[n + 1] : SSet.{u}).obj d) (i : Fin 2),
          y = ⟨(b, endSimplex d i), end_mem_cylinderRim T d b i⟩) ∨
        ∃ (b : (T : SSet.{u}).obj d) (r : (Δ[1] : SSet.{u}).obj d),
          y = ⟨(b.1, r), mem_cylinderRim T b.2 r⟩ := fun {d} y => by
    rcases (Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2 with h | h
    · obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
      exact Or.inl ⟨y.1.1, i, Subtype.ext (Prod.ext rfl hi)⟩
    · exact Or.inr ⟨⟨y.1.1, h⟩, y.1.2, rfl⟩
  let Hc' : Δ[1] ⊗ ((L ⊗ Δ[n + 1]) ⊗ Δ[1]) ⟶ B :=
    lift (lift (snd _ _ ≫ fst _ _ ≫ fst _ _) (lift (snd _ _ ≫ fst _ _ ≫ snd _ _) (fst _ _)))
      (snd _ _ ≫ snd _ _) ≫ Hc
  obtain ⟨Ψ, hΨk, -, hΨp⟩ := exists_lift_homotopy_one (p := p) (cylinderRim T)
    (mem_cylinderRim_zero T) k G₂ Hc'
    (by
      ext d y
      rcases hcases y with ⟨⟨l, q⟩, i, rfl⟩ | ⟨⟨b, hb⟩, r, rfl⟩
      · fin_cases i
        · exact hk₀ d _ _
        · exact (hk₁ d _ _).trans ((congrArg (fun φ : Δ[n + 1] ⟶ X => φ.app d q) hW₁).trans
            (congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ X => φ.app d (l, q)) h₂).symm)
      · exact hkT d _ _ r)
    (by
      ext d ⟨t, y⟩
      rcases hcases y with ⟨⟨l, q⟩, i, rfl⟩ | ⟨⟨⟨l, q⟩, hq⟩, r, rfl⟩
      · fin_cases i
        · refine (congrArg (p.app d) (hk₀ d t (l, q))).trans ?_
          exact (congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ B => φ.app d (l, q)) hap).trans
            (congrArg (fun φ : L ⊗ (Δ[n + 1] ⊗ Δ[1]) ⟶ B => φ.app d (l, (q, t))) hd₀).symm
        · refine (congrArg (p.app d) (hk₁ d t (l, q))).trans ?_
          exact (congrArg (fun φ : Δ[1] ⊗ Δ[n + 1] ⟶ B => φ.app d (t, q)) hWp).trans
            (congrArg (fun φ : L ⊗ (Δ[n + 1] ⊗ Δ[1]) ⟶ B => φ.app d (l, (q, t))) hd₁).symm
      · refine (congrArg (p.app d) (hkT d t ⟨(l, q), hq⟩ r)).trans ?_
        refine (congrArg (fun φ : (L ⊗ Δ[n + 1]) ⊗ Δ[1] ⟶ B => φ.app d ((l, q), r))
          hc₁).symm.trans ?_
        have h : ∀ t', Hc.app d ((l, (q, t')), r) = v.app d q := fun t' =>
          congrArg (fun φ : (L ⊗ (Y ⊗ Δ[1])) ⊗ Δ[1] ⟶ B => φ.app d ((l, (⟨q, hq⟩, t')), r)) hcY
        exact (h (endSimplex d 1)).trans (h t).symm)
    (by
      ext d ⟨⟨l, q⟩, r⟩
      exact (congrArg (fun φ : (L ⊗ Δ[n + 1]) ⊗ Δ[1] ⟶ B => φ.app d ((l, q), r)) hc₁).symm)
    (fun m b _ hb => by
      obtain ⟨-, hone, -⟩ := ends_of_not_mem_cylinderRim hb
      let q : Y _⦋0⦌ := ⟨(Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b.1.2, by
        rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]; exact Set.mem_univ _⟩
      refine hdeg (e.app _ q) _ ?_
      ext d t
      refine Eq.trans ?_ ((hW d t ((const q : (Δ[1] : SSet.{u}) ⟶ Y).app d t)).trans
        (NatTrans.naturality_apply e _ _))
      refine Eq.trans ?_ (hk₁ d t ((L.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (L.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b.1.1)),
          ((const q : (Δ[1] : SSet.{u}) ⟶ Y).app d t).1))
      exact congrArg (fun w => k.app d (t, w))
        (Subtype.ext (Prod.ext rfl (stdSimplex.ext _ _ fun _ => hone))))
  have hΨ : ∀ d r (y : (cylinderRim T : SSet.{u}).obj d), Ψ.app d (r, y.1) = k.app d (r, y) :=
    fun d r y => congrArg (fun φ : Δ[1] ⊗ (cylinderRim T : SSet.{u}) ⟶ X => φ.app d (r, y)) hΨk
  let zero (K : SSet.{u}) : K ⟶ Δ[1] ⊗ K := lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)
  have hWv : (zero Δ[n + 1] ≫ W) ≫ p = v := by
    rw [Category.assoc, hWp, ← Category.assoc, comp_lift, lift_fst, lift_snd]
    exact he₀
  obtain ⟨c, hcc, hca⟩ := exists_hom (p := p) (L := L)
    (zero ((L ⊗ Δ[n + 1]) ⊗ Δ[1]) ≫ Ψ) (zero Δ[n + 1] ≫ W)
    (by
      ext d ⟨l, q⟩
      exact (hΨ d _ ⟨_, end_mem_cylinderRim T d (l, q) 1⟩).trans (hk₁ d _ _))
    (by
      rw [Category.assoc, hΨp, hWv]
      exact hc₀)
  refine ⟨c, ?_, ?_, ?_, by rw [hca, hWv]⟩
  · rw [hcc]
    ext d ⟨⟨l, q⟩, r⟩
    exact (hΨ d _ ⟨_, mem_cylinderRim T (b := (l, q.1)) q.2 r⟩).trans (hkT d _ ⟨(l, q.1), q.2⟩ r)
  · rw [hca]
    ext d q
    exact hW d _ q
  · rw [hcc]
    ext d ⟨l, q⟩
    exact (hΨ d _ ⟨_, end_mem_cylinderRim T d (l, q) 0⟩).trans (hk₀ d _ _)

/-- **A colimit relative to a composite is one relative to the first map** when its image is a
colimit relative to the second. -/
theorem isInitialOver_toDiagrams_comp [InnerFibration p] [Quasicategory B]
    (z : (relativeCones p L) _⦋0⦌)
    (h₂ : ∀ z₂ : (relativeCones (p ≫ π) L) _⦋0⦌, coneAt z₂ = coneAt z → apexAt z₂ = apexAt z →
      IsInitialOver (toDiagrams (p ≫ π) L) z₂)
    (h₁ : ∀ z₁ : (relativeCones π L) _⦋0⦌, coneAt z₁ = coneAt z ≫ p →
      apexAt z₁ = p.app _ (apexAt z) → IsInitialOver (toDiagrams π L) z₁) :
    IsInitialOver (toDiagrams p L) z := by
  intro n σ τ hστ hσ₀
  subst hσ₀
  let Y : SSet.{u} := (∂Δ[n + 1] : SSet.{u})
  let G : (L ⊗ Y) ⊗ Δ[1] ⟶ X := cone σ
  let e : Y ⟶ X := apex σ
  let a : L ⊗ Δ[n + 1] ⟶ X := relativeDiagrams.diagram τ
  let v : Δ[n + 1] ⟶ B := relativeDiagrams.base τ
  let b₀ : Y _⦋0⦌ := boundaryVertex n 0
  have hev : e ≫ p = ∂Δ[n + 1].ι ≫ v := by
    rw [← base_comp_toDiagrams, hστ, relativeDiagrams.base, Category.assoc]
  have hG₀ : ι₀ ≫ G = L ◁ ∂Δ[n + 1].ι ≫ a := by
    rw [← diagram_comp_toDiagrams, hστ, relativeDiagrams.diagram_natural]
  have hap : a ≫ p = snd _ _ ≫ v := relativeDiagrams.diagram_comp τ
  have hGp : G ≫ p = fst _ _ ≫ snd L Y ≫ ∂Δ[n + 1].ι ≫ v := by rw [cone_comp, hev]
  -- the boundary filled over `S`
  obtain ⟨τ₂, hτ₂d, hτ₂b⟩ := relativeDiagrams.exists_hom (p := p ≫ π) a (v ≫ π)
    (by rw [reassoc_of% hap])
  obtain ⟨σ₂, hσ₂c, hσ₂a⟩ := exists_hom (p := p ≫ π) G e (ι₁_cone σ) (by
    rw [reassoc_of% hGp, reassoc_of% hev])
  obtain ⟨l₂, hl₂, hl₂τ⟩ := h₂ (σ₂.app _ b₀) (by rw [coneAt_app, coneAt_app, hσ₂c])
    (congrArg (fun φ : Y ⟶ X => φ.app _ b₀) hσ₂a) n σ₂ τ₂ (relativeDiagrams.hom_ext
      (by rw [diagram_comp_toDiagrams, hσ₂c, relativeDiagrams.diagram_natural, hτ₂d, hG₀])
      (by
        rw [base_comp_toDiagrams, hσ₂a, relativeDiagrams.base, Category.assoc]
        exact (Category.assoc _ _ _).symm.trans
          ((hev =≫ π).trans ((Category.assoc _ _ _).trans (congrArg _ hτ₂b.symm))))) rfl
  let G₂ : (L ⊗ Δ[n + 1]) ⊗ Δ[1] ⟶ X := cone l₂
  let e₂ : Δ[n + 1] ⟶ X := apex l₂
  have hG₂ : (L ◁ ∂Δ[n + 1].ι) ▷ Δ[1] ≫ G₂ = G := by rw [← cone_natural, hl₂, hσ₂c]
  have he₂ : ∂Δ[n + 1].ι ≫ e₂ = e := by
    rw [← hσ₂a, ← hl₂]
    exact (Category.assoc _ _ _).symm
  have hG₂₀ : ι₀ ≫ G₂ = a := by rw [← diagram_comp_toDiagrams, hl₂τ, hτ₂d]
  have he₂π : e₂ ≫ p ≫ π = v ≫ π := by rw [← hτ₂b, ← hl₂τ, base_comp_toDiagrams]
  -- two families of cones in `B`: the given one and the image of the filler
  obtain ⟨u₀, hu₀c, hu₀a⟩ := exists_hom (p := π) (fst _ _ ≫ snd L Δ[n + 1] ≫ v) v
    (by rw [ι₁_fst_assoc]) (by simp only [Category.assoc])
  obtain ⟨u₁, hu₁c, hu₁a⟩ := exists_hom (p := π) (G₂ ≫ p) (e₂ ≫ p)
    (by rw [← Category.assoc, ι₁_cone, Category.assoc])
    (by rw [Category.assoc, cone_comp]; rfl)
  have huY : ∂Δ[n + 1].ι ≫ u₀ = ∂Δ[n + 1].ι ≫ u₁ := by
    refine hom_ext ?_ ?_
    · rw [cone_natural, cone_natural, hu₀c, hu₁c, reassoc_of% hG₂, hGp]
      rfl
    · rw [apex, apex, Category.assoc, Category.assoc]
      change ∂Δ[n + 1].ι ≫ apex u₀ = ∂Δ[n + 1].ι ≫ apex u₁
      rw [hu₀a, hu₁a, reassoc_of% he₂, hev]
  have huτ : u₁ ≫ toDiagrams π L = u₀ ≫ toDiagrams π L := by
    refine relativeDiagrams.hom_ext ?_ ?_
    · rw [diagram_comp_toDiagrams, diagram_comp_toDiagrams, hu₀c, hu₁c, reassoc_of% hG₂₀, hap,
        ι₀_fst_assoc]
    · rw [base_comp_toDiagrams, base_comp_toDiagrams, hu₀a, hu₁a, Category.assoc, he₂π]
  -- they are homotopic relative to the boundary; the filler moves back along the homotopy
  obtain ⟨F, hF₀, hF₁, hFY, hFτ⟩ := IsInitialOver.exists_homotopy huY huτ (by
    rw [show u₀.app _ b₀.1 = (∂Δ[n + 1].ι ≫ u₁).app _ b₀ by rw [← huY]; rfl]
    refine h₁ _ ?_ ?_
    · rw [coneAt_app, coneAt_app, cone_natural, hu₁c, reassoc_of% hG₂]
      exact (Category.assoc _ _ _).symm
    · exact (congrArg (fun φ : Δ[n + 1] ⟶ B => φ.app _ b₀.1) hu₁a).trans
        (congrArg (p.app _) (congrArg (fun φ : Y ⟶ X => φ.app _ b₀) he₂)))
  obtain ⟨c, hcY, hceY, hc₀, hcv⟩ := exists_lift_of_homotopy (p := p) G₂ e₂ (ι₁_cone l₂) v
    (by rw [reassoc_of% hG₂₀, hap]) (cone F) (apex F)
    (by rw [← cone_natural, hF₀, hu₀c]) (by rw [← cone_natural, hF₁, hu₁c])
    (by rw [← cone_natural, hFY, cone_natural, cone_natural, hu₀c]; rfl)
    (by rw [← diagram_comp_toDiagrams, hFτ, relativeDiagrams.diagram_natural,
      diagram_comp_toDiagrams, hu₀c, ι₀_fst_assoc, whiskerLeft_snd_assoc])
    (ι₁_cone F) (by rw [← hu₀a, ← hF₀]; exact (Category.assoc _ _ _).symm)
    (by rw [← hu₁a, ← hF₁]; exact (Category.assoc _ _ _).symm)
    (by rw [← hu₀a, apex, reassoc_of% hFY])
  refine ⟨c, hom_ext ?_ ?_, relativeDiagrams.hom_ext ?_ ?_⟩
  · rw [cone_natural, hcY, hG₂]
  · rw [apex, Category.assoc]
    exact hceY.trans he₂
  · rw [diagram_comp_toDiagrams, hc₀, hG₂₀]
  · rw [base_comp_toDiagrams, hcv]

end relativeCones

end InfinityCat
