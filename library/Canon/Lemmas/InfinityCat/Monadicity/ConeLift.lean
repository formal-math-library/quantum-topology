/-
Cones in relative nerves that are initial over their diagrams.
-/
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibration
import Canon.Lemmas.InfinityCat.RelativeColimit

/-!
# Relative colimits in relative nerves

For a map of relative nerves over the same index category a cone is initial over its diagram as
soon as, pushed to the value at the end of any chain of the index category that starts at it, it
is initial over its diagram for the component there.  For a component that is a projection
`T ⊗ C ⟶ T` this asks that its part in `C` be a colimit cocone.  Nothing is asked of the edges
of the base, which in the case of modules are only locally coCartesian (compare Lurie, *Higher
algebra*, Lemma 4.7.3.12).

## Main results

* `InfinityCat.Monadicity.isInitialOver_toDiagrams_fst`
* `InfinityCat.Monadicity.isInitialOver_toDiagrams_nerveMapNat`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)
open relativeCones (cone apex coneAt apexAt toDiagrams)

noncomputable section

variable {I : Type u} [SmallCategory I] {F G : I ⥤ SSet.{u}} {n : SimplexCategory}

/-- Pushing to the last value commutes with restriction, for maps known up to equality. -/
theorem comp_pushLast' (b : stdSimplex.obj n ⟶ nerve I) {A B : SSet.{u}} (i : B ⟶ A)
    {g : A ⟶ stdSimplex.obj n} {σ : A ⟶ relativeNerve F}
    (h : σ ≫ Export.relativeNerve.proj F = g ≫ b)
    {g' : B ⟶ stdSimplex.obj n} {σ' : B ⟶ relativeNerve F} (hg : i ≫ g = g') (hσ : i ≫ σ = σ')
    (h' : σ' ≫ Export.relativeNerve.proj F = g' ≫ b) :
    i ≫ pushLast b g σ h = pushLast b g' σ' h' := by
  subst hg hσ
  rfl

/-- Pushing to the last value depends only on the maps. -/
theorem pushLast_congr (b : stdSimplex.obj n ⟶ nerve I) {A : SSet.{u}}
    {g g' : A ⟶ stdSimplex.obj n} {σ σ' : A ⟶ relativeNerve F} (hg : g = g') (hσ : σ = σ')
    (h : σ ≫ Export.relativeNerve.proj F = g ≫ b)
    (h' : σ' ≫ Export.relativeNerve.proj F = g' ≫ b) :
    pushLast b g σ h = pushLast b g' σ' h' := by
  subst hg hσ
  rfl

/-- The value pushed to the last object at a simplex depends only on the images of the simplex. -/
theorem pushLast_app_congr (b : stdSimplex.obj n ⟶ nerve I) {A A' : SSet.{u}}
    {g : A ⟶ stdSimplex.obj n} {g' : A' ⟶ stdSimplex.obj n} {σ : A ⟶ relativeNerve F}
    {σ' : A' ⟶ relativeNerve F} (h : σ ≫ Export.relativeNerve.proj F = g ≫ b)
    (h' : σ' ≫ Export.relativeNerve.proj F = g' ≫ b) {k : SimplexCategory} (a : A.obj (op k))
    (a' : A'.obj (op k)) (hg : g.app (op k) a = g'.app (op k) a')
    (hσ : σ.app (op k) a = σ'.app (op k) a') :
    (pushLast b g σ h).app (op k) a = (pushLast b g' σ' h').app (op k) a' := by
  obtain ⟨k⟩ := k
  have e : SSet.yonedaEquiv.symm a ≫ pushLast b g σ h =
      SSet.yonedaEquiv.symm a' ≫ pushLast b g' σ' h' := by
    refine (comp_pushLast' b (SSet.yonedaEquiv.symm a) h ?_ ?_ (by rw [Category.assoc, h',
      Category.assoc])).trans (comp_pushLast' b (SSet.yonedaEquiv.symm a') h' rfl rfl _).symm
    · rw [SSet.yonedaEquiv_symm_comp, hg, ← SSet.yonedaEquiv_symm_comp]
    · rw [SSet.yonedaEquiv_symm_comp, hσ, ← SSet.yonedaEquiv_symm_comp]
  have e' := congrArg SSet.yonedaEquiv e
  rwa [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at e'

/-- A cone in a product `T ⊗ C`, over the projection to `T`, is initial over its diagram if its
part in `C` is a colimit cocone. -/
theorem isInitialOver_toDiagrams_fst {T C L : SSet.{u}} [Quasicategory C]
    (z : (relativeCones (fst T C) L) _⦋0⦌)
    (hz : IsColimitCocone (coneAt z ≫ snd T C) ((snd T C).app _ (apexAt z))) :
    IsInitialOver (toDiagrams (fst T C) L) z := by
  intro m σ τ hστ hσ₀
  let a := relativeDiagrams.diagram τ
  let v := relativeDiagrams.base τ
  have hdiag : ι₀ ≫ cone σ = L ◁ ∂Δ[m + 1].ι ≫ a := by
    rw [← relativeCones.diagram_comp_toDiagrams, hστ, relativeDiagrams.diagram_natural]
  have hbase : apex σ ≫ fst T C = ∂Δ[m + 1].ι ≫ v := by
    rw [← relativeCones.base_comp_toDiagrams, hστ, relativeDiagrams.base, Category.assoc]
  obtain ⟨K, w, hK, hw, hK₀, hK₁⟩ := exists_cone_extension (a ≫ snd T C) (cone σ ≫ snd T C)
    (apex σ ≫ snd T C) (by rw [← Category.assoc, hdiag, Category.assoc])
    (by rw [← Category.assoc, relativeCones.ι₁_cone, Category.assoc]) (by
      subst hσ₀
      rw [← Category.assoc, ← relativeCones.coneAt_app]
      exact hz)
  obtain ⟨c, hc, hcv⟩ := relativeCones.exists_hom (p := fst T C) (L := L)
    (lift (fst _ _ ≫ snd L Δ[m + 1] ≫ v) K) (lift v w)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst]
        rw [← Category.assoc, ι₁_fst, Category.id_comp]
      · simp only [Category.assoc, lift_snd]
        exact hK₁)
    (by simp only [lift_fst])
  refine ⟨c, relativeCones.hom_ext ?_ ?_, relativeDiagrams.hom_ext ?_ ?_⟩
  · rw [relativeCones.cone_natural, hc]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [relativeCones.cone_comp, hbase, Category.assoc, lift_fst]
      ext d x
      rfl
    · rw [Category.assoc, lift_snd, hK]
  · rw [apex, Category.assoc]
    change ∂Δ[m + 1].ι ≫ apex c = apex σ
    rw [hcv]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, hbase]
    · rw [Category.assoc, lift_snd, hw]
  · rw [relativeCones.diagram_comp_toDiagrams, hc]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ← Category.assoc, ι₀_fst, Category.id_comp]
      exact (relativeDiagrams.diagram_comp τ).symm
    · rw [Category.assoc, lift_snd, hK₀]
  · rw [relativeCones.base_comp_toDiagrams, hcv, lift_fst]

/-- **Relative colimits in relative nerves.** A cone for the map of relative nerves of `α` is
initial over its diagram if, whenever its vertex is the first vertex of a chain, every cone with
the pushed cone and apex as parts is initial over its diagram for the component of `α` at the
last object of the chain. -/
theorem isInitialOver_toDiagrams_nerveMapNat (α : F ⟶ G) {L : SSet.{u}}
    (z : (relativeCones (nerveMapNat α) L) _⦋0⦌)
    (hz : ∀ (m : ℕ) (b : Δ[m + 1] ⟶ nerve I)
      (h : coneAt z ≫ Export.relativeNerve.proj F =
        const (stdSimplex.obj₀Equiv.symm 0) ≫ b)
      (h' : (const (apexAt z) : Δ[0] ⟶ relativeNerve F) ≫ Export.relativeNerve.proj F =
        const (stdSimplex.obj₀Equiv.symm 0) ≫ b)
      (z' : (relativeCones (α.app (lastObj b (topSimplex ⦋m + 1⦌))) L) _⦋0⦌),
      coneAt z' = pushLast b _ (coneAt z) h →
      apexAt z' = (pushLast b _ _ h').app _ (stdSimplex.obj₀Equiv.symm 0) →
      IsInitialOver (toDiagrams (α.app (lastObj b (topSimplex ⦋m + 1⦌))) L) z') :
    IsInitialOver (toDiagrams (nerveMapNat α) L) z := by
  intro m σ τ hστ hσ₀
  let Y : SSet.{u} := (∂Δ[m + 1] : SSet.{u})
  let i : Y ⟶ Δ[m + 1] := ∂Δ[m + 1].ι
  let K := cone σ
  let e := apex σ
  let a := relativeDiagrams.diagram τ
  let v := relativeDiagrams.base τ
  let b : Δ[m + 1] ⟶ nerve I := v ≫ Export.relativeNerve.proj G
  have hdiag : ι₀ ≫ K = L ◁ i ≫ a := by
    rw [← relativeCones.diagram_comp_toDiagrams, hστ, relativeDiagrams.diagram_natural]
  have hev : e ≫ nerveMapNat α = i ≫ v := by
    rw [← relativeCones.base_comp_toDiagrams, hστ, relativeDiagrams.base, Category.assoc]
  have hKv : K ≫ nerveMapNat α = (fst _ _ ≫ snd L Y ≫ i) ≫ v := by
    rw [relativeCones.cone_comp, hev, Category.assoc, Category.assoc]
  have hav : a ≫ nerveMapNat α = snd L Δ[m + 1] ≫ v := relativeDiagrams.diagram_comp τ
  have hproj : ∀ {Z : SSet.{u}} (f : Z ⟶ relativeNerve F) (g : Z ⟶ Δ[m + 1]),
      f ≫ nerveMapNat α = g ≫ v → f ≫ Export.relativeNerve.proj F = g ≫ b := fun {Z} f g h => by
    rw [← nerveMapNat_proj α, ← Category.assoc, h, Category.assoc]
  have hvb : v ≫ Export.relativeNerve.proj G = 𝟙 _ ≫ b := (Category.id_comp _).symm
  have he : e ≫ Export.relativeNerve.proj F = i ≫ b := hproj e i hev
  have hK : K ≫ Export.relativeNerve.proj F = (fst _ _ ≫ snd L Y ≫ i) ≫ b := hproj K _ hKv
  have ha : a ≫ Export.relativeNerve.proj F = snd L Δ[m + 1] ≫ b := hproj a _ hav
  let e' := pushLast b i e he
  let K' := pushLast b _ K hK
  let a' := pushLast b _ a ha
  let v' := pushLast b (𝟙 _) v hvb
  let α' := α.app (lastObj b (topSimplex ⦋m + 1⦌))
  have hpush : ∀ {Z : SSet.{u}} (f : Z ⟶ relativeNerve F) (g : Z ⟶ Δ[m + 1])
      (h : f ≫ nerveMapNat α = g ≫ v),
      pushLast b g f (hproj f g h) ≫ α' = g ≫ v' := fun {Z} f g h => by
    rw [← pushLast_nerveMapNat α b g f _ (by rw [h, Category.assoc]),
      comp_pushLast' b g hvb (Category.comp_id g) h.symm]
  obtain ⟨σ', hσ'K, hσ'e⟩ := relativeCones.exists_hom (p := α') (L := L) K' e'
    ((comp_pushLast' b ι₁ hK (g' := snd L Y ≫ i) (σ' := snd L Y ≫ e)
        (by rw [← Category.assoc, ι₁_fst, Category.id_comp]) (relativeCones.ι₁_cone σ)
        (by rw [Category.assoc, he, Category.assoc])).trans
      (comp_pushLast' b (snd L Y) he rfl rfl (by rw [Category.assoc, he, Category.assoc])).symm)
    (by rw [hpush K _ hKv, hpush e i hev]; simp only [Category.assoc]; rfl)
  obtain ⟨τ', hτ'a, hτ'v⟩ := relativeDiagrams.exists_hom (p := α') (L := L) a' v'
    (hpush a _ hav)
  have hστ' : σ' ≫ toDiagrams α' L = i ≫ τ' := by
    refine relativeDiagrams.hom_ext ?_ ?_
    · rw [relativeCones.diagram_comp_toDiagrams, hσ'K, relativeDiagrams.diagram_natural, hτ'a]
      exact (comp_pushLast' b ι₀ hK (g' := L ◁ i ≫ snd L Δ[m + 1]) (σ' := L ◁ i ≫ a)
        (by rw [← Category.assoc, ι₀_fst, Category.id_comp, whiskerLeft_snd]) hdiag
        (by rw [Category.assoc, ha, Category.assoc])).trans
        (comp_pushLast' b (L ◁ i) ha rfl rfl (by rw [Category.assoc, ha, Category.assoc])).symm
    · rw [relativeCones.base_comp_toDiagrams, hσ'e, relativeDiagrams.base, Category.assoc]
      change e' ≫ α' = i ≫ relativeDiagrams.base τ'
      rw [hτ'v, hpush e i hev]
  let y₀ : Y _⦋0⦌ := boundaryVertex m 0
  have hi₀ : i.app _ y₀ = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.ext _ _ fun _ => rfl
  let j : L ⊗ Δ[1] ⟶ (L ⊗ Y) ⊗ Δ[1] := lift (𝟙 L) (const y₀) ▷ Δ[1]
  have hj : coneAt z = j ≫ K := by
    rw [← hσ₀, relativeCones.coneAt_app]
  have hjg : j ≫ fst _ _ ≫ snd L Y ≫ i = const (stdSimplex.obj₀Equiv.symm 0) := by
    rw [whiskerRight_fst_assoc, lift_snd_assoc, const_comp, hi₀, comp_const]
  have hzc : coneAt z ≫ Export.relativeNerve.proj F =
      const (stdSimplex.obj₀Equiv.symm 0) ≫ b := by
    rw [hj, Category.assoc, hK, ← Category.assoc, hjg]
  have hz₀ : (const (apexAt z) : Δ[0] ⟶ relativeNerve F) = const y₀ ≫ e := by
    rw [const_comp, ← hσ₀]
    rfl
  have hza : (const (apexAt z) : Δ[0] ⟶ relativeNerve F) ≫ Export.relativeNerve.proj F =
      const (stdSimplex.obj₀Equiv.symm 0) ≫ b := by
    rw [hz₀, Category.assoc, he, ← Category.assoc, const_comp, hi₀]
  obtain ⟨c', hc'σ, hc'τ⟩ := hz m b hzc hza (σ'.app _ y₀)
    (by
      rw [relativeCones.coneAt_app, hσ'K]
      exact comp_pushLast' b j hK hjg hj.symm hzc)
    (by
      refine (congrArg (fun φ : Y ⟶ _ => φ.app _ y₀) hσ'e).trans ?_
      rw [← comp_pushLast' b (const y₀ : Δ[0] ⟶ Y) he
        (by rw [const_comp, hi₀]) hz₀.symm hza]
      exact congrArg (e'.app _) (const_app_vertex y₀ _).symm)
    m σ' τ' hστ' rfl
  have hc'K : (L ◁ i) ▷ Δ[1] ≫ cone c' = K' := by
    rw [← relativeCones.cone_natural, hc'σ, hσ'K]
  have hc'e : i ≫ apex c' = e' := by
    rw [← hσ'e, ← hc'σ, apex, apex, Category.assoc]
  have hc'v : apex c' ≫ α' = v' := by
    rw [← relativeCones.base_comp_toDiagrams, hc'τ, hτ'v]
  have hc'a : ι₀ ≫ cone c' = a' := by
    rw [← relativeCones.diagram_comp_toDiagrams, hc'τ, hτ'a]
  -- the apexes
  obtain ⟨w, hwb, hwe, hwv, hwp⟩ := exists_lift_over_last b α (𝟙 _) (B := ∂Δ[m + 1])
    last_mem_of_notMem_boundary e v hvb
    (he.trans (congrArg (· ≫ b) (Category.comp_id i).symm)) hev (apex c')
    (hc'e.trans (pushLast_congr b (Category.comp_id i).symm rfl _ _)) hc'v
  -- the cones
  let T : (L ⊗ Δ[m + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[m + 1] : Subcomplex.{u} _).preimage (snd L Δ[m + 1])
  let ε : (T : SSet.{u}) ⟶ L ⊗ Y := lift (T.ι ≫ fst _ _)
    (Subcomplex.lift (T.ι ≫ snd _ _) (by
      rintro d _ ⟨q, rfl⟩
      exact q.2))
  have hε : ε ≫ L ◁ i = T.ι := by ext d x <;> rfl
  obtain ⟨f, hf₀, hf₁, hfT⟩ := exists_glueEnds T (ε ▷ Δ[1] ≫ K) a (snd L Δ[m + 1] ≫ w)
    (by rw [ι₀_comp_assoc, hdiag, ← Category.assoc, hε])
    (by
      rw [ι₁_comp_assoc, relativeCones.ι₁_cone]
      ext d x
      exact (congrArg (fun φ : Y ⟶ relativeNerve F => φ.app d ⟨x.1.2, x.2⟩) hwe).symm)
  let B := T.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let g : (L ⊗ Δ[m + 1]) ⊗ Δ[1] ⟶ Δ[m + 1] := fst _ _ ≫ snd L Δ[m + 1]
  have hcases : ∀ {d} (y : (B : SSet.{u}).obj d),
      y.1.2 = endSimplex d 0 ∨ y.1.2 = endSimplex d 1 ∨ y.1.1 ∈ T.obj d := fun {d} y => by
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 y.2 with h | h
    · obtain ⟨k, hk⟩ := exists_eq_endSimplex_of_mem_boundary h
      fin_cases k
      · exact Or.inl hk
      · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr h)
  have hfv : f ≫ nerveMapNat α = (B.ι ≫ g) ≫ v := by
    ext d y
    change (nerveMapNat α).app d (f.app d y) = v.app d y.1.1.2
    rcases hcases y with h | h | h
    · rw [hf₀ d y h]
      exact congrArg (fun φ : L ⊗ Δ[m + 1] ⟶ _ => φ.app d y.1.1) hav
    · rw [hf₁ d y h]
      exact congrArg (fun φ : Δ[m + 1] ⟶ _ => φ.app d y.1.1.2) hwv
    · rw [hfT d y h]
      exact congrArg (fun φ : (L ⊗ Y) ⊗ Δ[1] ⟶ _ => φ.app d (ε.app d ⟨y.1.1, h⟩, y.1.2)) hKv
  have hB : ∀ (k : SimplexCategory) (x : ((L ⊗ Δ[m + 1]) ⊗ Δ[1] : SSet.{u}).obj (op k)),
      x ∉ B.obj (op k) →
        (stdSimplex.objEquiv (g.app (op k) x)).toOrderHom (Fin.last k.len) = Fin.last (m + 1) :=
    fun k x hx => last_mem_of_notMem_boundary k x.1.2 fun h =>
      hx ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
  have hf : f ≫ Export.relativeNerve.proj F = (B.ι ≫ g) ≫ b := hproj f _ hfv
  have hfp : B.ι ≫ cone c' = pushLast b (B.ι ≫ g) f hf := by
    ext d y
    obtain ⟨⟨k⟩⟩ := d
    change (cone c').app _ y.1 = (pushLast b (B.ι ≫ g) f hf).app _ y
    rcases hcases y with h | h | h
    · refine (congrArg (fun t => (cone c').app _ (y.1.1, t)) h).trans ?_
      refine (congrArg (fun φ : L ⊗ Δ[m + 1] ⟶ _ => φ.app _ y.1.1) hc'a).trans ?_
      exact pushLast_app_congr b ha hf y.1.1 y rfl (hf₀ _ y h).symm
    · refine (congrArg (fun t => (cone c').app _ (y.1.1, t)) h).trans ?_
      refine (congrArg (fun φ : L ⊗ Δ[m + 1] ⟶ _ => φ.app _ y.1.1)
        (relativeCones.ι₁_cone c')).trans ?_
      refine (congrArg (fun φ : Δ[m + 1] ⟶ _ => φ.app _ y.1.1.2) hwp).symm.trans ?_
      exact pushLast_app_congr b hwb hf y.1.1.2 y rfl (hf₁ _ y h).symm
    · refine (congrArg (fun φ : (L ⊗ Y) ⊗ Δ[1] ⟶ _ =>
        φ.app _ (ε.app _ ⟨y.1.1, h⟩, y.1.2)) hc'K).trans ?_
      exact pushLast_app_congr b hK hf (ε.app _ ⟨y.1.1, h⟩, y.1.2) y rfl (hfT _ y h).symm
  obtain ⟨W, hWb, hWB, hWv, -⟩ := exists_lift_over_last b α g hB f (g ≫ v)
    (by rw [Category.assoc]) hf hfv (cone c') hfp (by
      rw [relativeCones.cone_comp, hc'v]
      exact (Category.assoc _ _ _).symm.trans
        (comp_pushLast' b g hvb (Category.comp_id g) rfl (by rw [Category.assoc])))
  have hW : ∀ {d} (y : (B : SSet.{u}).obj d), W.app d y.1 = f.app d y := fun {d} y =>
    congrArg (fun φ : (B : SSet.{u}) ⟶ relativeNerve F => φ.app d y) hWB
  obtain ⟨c, hc, hcw⟩ := relativeCones.exists_hom (p := nerveMapNat α) (L := L) W w
    (by
      ext d x
      exact (hW ⟨_, end_mem_cylinderRim T d x 1⟩).trans (hf₁ d _ rfl))
    (by rw [hWv, hwv, Category.assoc])
  refine ⟨c, relativeCones.hom_ext ?_ ?_, relativeDiagrams.hom_ext ?_ ?_⟩
  · rw [relativeCones.cone_natural, hc]
    ext d ⟨⟨l, q⟩, t⟩
    exact (hW ⟨_, mem_cylinderRim T (b := (l, q.1)) q.2 t⟩).trans
      (hfT d ⟨_, mem_cylinderRim T (b := (l, q.1)) q.2 t⟩ q.2)
  · rw [apex, Category.assoc]
    change i ≫ apex c = e
    rw [hcw, hwe]
  · rw [relativeCones.diagram_comp_toDiagrams, hc]
    ext d x
    exact (hW ⟨_, end_mem_cylinderRim T d x 0⟩).trans (hf₀ d _ rfl)
  · rw [relativeCones.base_comp_toDiagrams, hcw, hwv]

end

end InfinityCat.Monadicity
