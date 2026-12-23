import Canon.InfinityCat.CorrespondenceFamily
import Canon.InfinityCat.LocallyCoCartesianEdge

/-!
# Locally coCartesian edges of a pullback along families that end in a point

Let `A ⟶ Q` and `R ⟶ Q` lie over a map of bases `S ⟶ T`.  If simplices of `R` and of `Q` whose
vertices after the first lie over a distinguished class of vertices of `T` are determined by their
first vertex, then a locally coCartesian edge of `A` whose target lies over that class gives one
of `A ×_Q R`.  Families on correspondences are of this kind for the tuples without colours.

## Main results

* `LanglandsSpectral.isLocallyCoCartesianEdge_pullback`: the edge of the pullback.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet

noncomputable section

namespace LanglandsSpectral

open InfinityCat

/-- The simplices of `R` whose vertices after the first lie over `E` are determined by the first
vertex, which does not matter if it lies over `E` as well. -/
def IsDeterminedAtStart {R T : SSet.{u}} (p : R ⟶ T) (E : T _⦋0⦌ → Prop) : Prop :=
  ∀ ⦃m : ℕ⦄ (z z' : Δ[m] ⟶ R), z ≫ p = z' ≫ p →
    (∀ i : Fin (m + 1), i ≠ 0 → E ((z ≫ p).app _ (stdSimplex.obj₀Equiv.symm i))) →
    (E ((z ≫ p).app _ (stdSimplex.obj₀Equiv.symm 0)) ∨
      z.app _ (stdSimplex.obj₀Equiv.symm 0) = z'.app _ (stdSimplex.obj₀Equiv.symm 0)) →
    z = z'

/-- Every vertex of `R` extends to a simplex over any simplex of `T` starting at its image whose
other vertices lie over `E`. -/
def HasExtensionsFromStart {R T : SSet.{u}} (p : R ⟶ T) (E : T _⦋0⦌ → Prop) : Prop :=
  ∀ ⦃m : ℕ⦄ (t : Δ[m] ⟶ T) (v : R _⦋0⦌),
    (∀ i : Fin (m + 1), i ≠ 0 → E (t.app _ (stdSimplex.obj₀Equiv.symm i))) →
    p.app _ v = t.app _ (stdSimplex.obj₀Equiv.symm 0) →
    ∃ z : Δ[m] ⟶ R, z ≫ p = t ∧ z.app _ (stdSimplex.obj₀Equiv.symm 0) = v

/-- Two maps out of a simplicial set agree if they agree on the non-degenerate simplices. -/
theorem hom_ext_of_nonDegenerate {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : ∀ (m : ℕ) (x : X _⦋m⦌), x ∈ X.nonDegenerate m → f.app _ x = g.app _ x) : f = g := by
  ext ⟨d⟩ x
  induction d using SimplexCategory.rec with | _ m
  obtain ⟨l, φ, _, ⟨y, hy⟩, rfl⟩ := X.exists_nonDegenerate x
  exact (NatTrans.naturality_apply f φ.op y).trans
    ((congrArg _ (h l y hy)).trans (NatTrans.naturality_apply g φ.op y).symm)

/-- The first vertex of a horn. -/
def hornFirstVertex (n : ℕ) : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌ :=
  (Λ[n + 2, 0] : SSet.{u}).δ 1 (hornInitialEdge n)

theorem hornFirstVertex_val (n : ℕ) :
    (hornFirstVertex.{u} n).1 = stdSimplex.obj₀Equiv.symm 0 := by
  ext j
  fin_cases j
  rfl

/-- A vertex of a simplex of a horn, read in the simplex. -/
theorem vertex_of_horn {n m : ℕ} (x : (Λ[n + 2, 0] : SSet.{u}) _⦋m⦌) (i : Fin (m + 1)) :
    (SSet.yonedaEquiv.symm x ≫ Λ[n + 2, 0].ι).app _ (stdSimplex.obj₀Equiv.symm i) =
      stdSimplex.obj₀Equiv.symm (x.1 i) := by
  ext j
  fin_cases j
  rfl

/-- A map to the edge that sends the edge from the first vertex identically sends the other
vertices to the last. -/
theorem app_vertex_eq_one {n : ℕ} (τ : Δ[n + 2] ⟶ (Δ[1] : SSet.{u}))
    (h : (Λ[n + 2, 0].ι ≫ τ).app _ (hornInitialEdge n) = SSet.yonedaEquiv (𝟙 Δ[1]))
    (i : Fin (n + 3)) (hi : i ≠ 0) :
    τ.app _ (stdSimplex.obj₀Equiv.symm i) = stdSimplex.obj₀Equiv.symm 1 := by
  obtain ⟨φ, rfl⟩ : ∃ φ : ⦋n + 2⦌ ⟶ ⦋1⦌, stdSimplex.map φ = τ :=
    ⟨stdSimplex.objEquiv (SSet.yonedaEquiv τ), SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_map, Equiv.symm_apply_apply])⟩
  have h₂ : φ.toOrderHom 1 = 1 := congrArg (fun y : (Δ[1] : SSet.{u}) _⦋1⦌ => y 1) h
  have h₃ : φ.toOrderHom 1 ≤ φ.toOrderHom i := φ.toOrderHom.monotone (Fin.one_le_of_ne_zero hi)
  rw [h₂] at h₃
  ext j
  fin_cases j
  exact congrArg Fin.val (le_antisymm (Fin.le_last _) h₃)

section

variable {A R Q S T : SSet.{u}} {q : A ⟶ S} {g : S ⟶ T} {pQ : Q ⟶ T} {pR : R ⟶ T} {col : A ⟶ Q}
  {F : R ⟶ Q} (hcol : col ≫ pQ = q ≫ g) (hF : F ≫ pQ = pR) {E : T _⦋0⦌ → Prop}
  (hQ : IsDeterminedAtStart pQ E) (hR : IsDeterminedAtStart pR E)
  (hx : HasExtensionsFromStart pR E)

include hcol hF hQ hR hx in
/-- A horn of the pullback fills when its part in `A` does. -/
theorem exists_filler_pullback {n : ℕ} (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ pullback col F)
    (a : Δ[n + 2] ⟶ A) (ha : Λ[n + 2, 0].ι ≫ a = σ₀ ≫ pullback.fst col F)
    (ht : ∀ i : Fin (n + 3), i ≠ 0 →
      E ((a ≫ q ≫ g).app _ (stdSimplex.obj₀Equiv.symm i))) :
    ∃ σ : Δ[n + 2] ⟶ pullback col F,
      Λ[n + 2, 0].ι ≫ σ = σ₀ ∧ σ ≫ pullback.fst col F = a := by
  set r₀ := σ₀ ≫ pullback.snd col F with hr
  have hr₀ : r₀ ≫ pR = Λ[n + 2, 0].ι ≫ a ≫ q ≫ g := by
    rw [reassoc_of% ha, hr, Category.assoc, ← hF, ← pullback.condition_assoc, hcol]
  obtain ⟨z, hz, hzv⟩ := hx (a ≫ q ≫ g) (r₀.app _ (hornFirstVertex n)) ht (by
    rw [← hornFirstVertex_val]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hr₀ (op ⦋0⦌)) (hornFirstVertex n))
  have hzι : Λ[n + 2, 0].ι ≫ z = r₀ := by
    refine hom_ext_of_nonDegenerate fun m x hm => ?_
    have hmono : StrictMono x.1 :=
      (stdSimplex.mem_nonDegenerate_iff_strictMono _).1
        ((Subcomplex.mem_nonDegenerate_iff _ x).1 hm)
    have hv : ∀ j, x.1 j ≠ 0 →
        E (((SSet.yonedaEquiv.symm x ≫ Λ[n + 2, 0].ι ≫ z) ≫ pR).app _
          (stdSimplex.obj₀Equiv.symm j)) := by
      intro j hj
      rw [Category.assoc, Category.assoc, hz, ← Category.assoc, NatTrans.comp_app_apply,
        vertex_of_horn]
      exact ht _ hj
    have key := hR (SSet.yonedaEquiv.symm x ≫ Λ[n + 2, 0].ι ≫ z) (SSet.yonedaEquiv.symm x ≫ r₀)
      (by simp only [Category.assoc, hz, hr₀])
      (fun i hi => hv i fun h0 => ?_) ?_
    · exact SSet.yonedaEquiv.symm.injective (by
        simpa only [SSet.yonedaEquiv_symm_comp] using key)
    · have := hmono (Fin.pos_iff_ne_zero.2 hi)
      rw [h0] at this
      exact absurd this (Fin.not_lt_zero _)
    · by_cases h0 : x.1 0 = 0
      · refine Or.inr ?_
        have e₁ : (SSet.yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm 0) =
            hornFirstVertex n :=
          Subtype.ext ((vertex_of_horn x 0).trans
            ((congrArg _ h0).trans (hornFirstVertex_val n).symm))
        rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, NatTrans.comp_app_apply, e₁]
        exact (congrArg (z.app _) (hornFirstVertex_val n)).trans hzv
      · exact Or.inl (hv 0 h0)
  have hcompat : a ≫ col = z ≫ F := by
    refine hQ _ _ (by simp only [Category.assoc, hcol, hF, hz])
      (fun i hi => by simpa only [Category.assoc, hcol] using ht i hi) (Or.inr ?_)
    rw [NatTrans.comp_app_apply z, hzv, ← hornFirstVertex_val]
    change (Λ[n + 2, 0].ι ≫ a ≫ col).app _ (hornFirstVertex n) =
      (r₀ ≫ F).app _ (hornFirstVertex n)
    rw [reassoc_of% ha, hr, Category.assoc, pullback.condition]
  refine ⟨pullback.lift a z hcompat, pullback.hom_ext ?_ ?_, pullback.lift_fst _ _ _⟩
  · rw [Category.assoc, pullback.lift_fst, ha]
  · rw [Category.assoc, pullback.lift_snd, hzι]

/-- The base change to an edge of the base of the map of a pullback to its first factor. -/
def edgeFibreMap (q : A ⟶ S) (col : A ⟶ Q) (F : R ⟶ Q) (f : Δ[1] ⟶ S) :
    pullback (pullback.fst col F ≫ q) f ⟶ pullback q f :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst col F) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)

/-- The map on base changes takes an edge with a given part over the base to its part in `A`. -/
theorem app_edgeFibreMap (q : A ⟶ S) (col : A ⟶ Q) (F : R ⟶ Q) (f : Δ[1] ⟶ S)
    (e : (pullback col F) _⦋1⦌)
    (h : SSet.yonedaEquiv.symm ((pullback.fst col F ≫ q).app _ e) = f)
    (h' : SSet.yonedaEquiv.symm (q.app _ ((pullback.fst col F).app _ e)) = f) :
    (edgeFibreMap q col F f).app _ (SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm e)
        (𝟙 Δ[1]) (by rw [Category.id_comp, SSet.yonedaEquiv_symm_comp, h]))) =
      SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm ((pullback.fst col F).app _ e))
        (𝟙 Δ[1]) (by rw [Category.id_comp, SSet.yonedaEquiv_symm_comp, h'])) := by
  rw [← SSet.yonedaEquiv_comp]
  refine congrArg _ (pullback.hom_ext ?_ ?_)
  · rw [Category.assoc, edgeFibreMap, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
      SSet.yonedaEquiv_symm_comp]
  · rw [Category.assoc, edgeFibreMap, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]

include hcol hF hQ hR hx in
/-- Over an edge of the base the edge of the pullback is coCartesian if its part in `A` is. -/
theorem isCoCartesianEdge_snd_pullback (f : Δ[1] ⟶ S)
    (hend : E (g.app _ (f.app _ (stdSimplex.obj₀Equiv.symm 1))))
    (y : (pullback (pullback.fst col F ≫ q) f) _⦋1⦌)
    (hy : (pullback.snd _ f).app _ y = SSet.yonedaEquiv (𝟙 Δ[1]))
    (he : IsCoCartesianEdge (pullback.snd q f) ((edgeFibreMap q col F f).app _ y)) :
    IsCoCartesianEdge (pullback.snd (pullback.fst col F ≫ q) f) y := by
  intro n σ₀ τ hσ hinit
  obtain ⟨a, ha, haτ⟩ := he n (σ₀ ≫ edgeFibreMap q col F f) τ
    (by simpa only [edgeFibreMap, Category.assoc, pullback.lift_snd] using hσ)
    (congrArg ((edgeFibreMap q col F f).app _) hinit)
  have hτ := app_vertex_eq_one τ
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋1⦌)) (hornInitialEdge n)).symm.trans
      ((congrArg ((pullback.snd _ f).app _) hinit).trans hy))
  obtain ⟨σ, hι, hfst⟩ := exists_filler_pullback hcol hF hQ hR hx (σ₀ ≫ pullback.fst _ _)
    (a ≫ pullback.fst _ _)
    (by rw [← Category.assoc, ha]; simp only [edgeFibreMap, Category.assoc, pullback.lift_fst])
    (fun i hi => by
      have h : (a ≫ pullback.fst q f) ≫ q ≫ g = τ ≫ f ≫ g := by
        rw [Category.assoc, pullback.condition_assoc, reassoc_of% haτ]
      rw [h]
      exact Eq.mp (congrArg (fun z => E (g.app _ (f.app _ z))) (hτ i hi).symm) hend)
  exact ⟨pullback.lift σ τ (by rw [reassoc_of% hfst, pullback.condition, reassoc_of% haτ]),
    pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, hι])
      (by rw [Category.assoc, pullback.lift_snd, hσ]), pullback.lift_snd _ _ _⟩

include hcol hF hQ hR hx in
/-- **Locally coCartesian edges in a pullback over families that end in a point.** -/
theorem isLocallyCoCartesianEdge_pullback (e : (pullback col F) _⦋1⦌)
    (hend : E (g.app _ (S.δ 0 (q.app _ ((pullback.fst col F).app _ e)))))
    (he : IsLocallyCoCartesianEdge q ((pullback.fst col F).app _ e)) :
    IsLocallyCoCartesianEdge (pullback.fst col F ≫ q) e := by
  refine isCoCartesianEdge_snd_pullback hcol hF hQ hR hx _ ?_ _ ?_ ?_
  · refine Eq.mp (congrArg (fun z => E (g.app _ z)) ?_) hend
    exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ =>
      S.map θ.op (q.app _ ((pullback.fst col F).app _ e))) (by decide)
  · rw [edgeOverImage, ← SSet.yonedaEquiv_comp, pullback.lift_snd]
  · refine Eq.mp (congrArg (IsCoCartesianEdge _) ?_) he
    exact (app_edgeFibreMap q col F _ _ rfl rfl).symm

include hcol hF hQ hR hx in
/-- A locally coCartesian edge of `A` with target over `E` lifts, from any vertex of the pullback
over its source, to one of the pullback. -/
theorem exists_locallyCoCartesianEdge_pullback (x : (pullback col F) _⦋0⦌) (e : A _⦋1⦌)
    (hx₀ : A.δ 1 e = (pullback.fst col F).app _ x) (hend : E (g.app _ (S.δ 0 (q.app _ e))))
    (he : IsLocallyCoCartesianEdge q e) :
    ∃ y : (pullback col F) _⦋1⦌, (pullback col F).δ 1 y = x ∧ (pullback.fst col F).app _ y = e ∧
      IsLocallyCoCartesianEdge (pullback.fst col F ≫ q) y := by
  let s : Δ[1] ⟶ A := SSet.yonedaEquiv.symm e
  let x' : Δ[0] ⟶ pullback col F := SSet.yonedaEquiv.symm x
  let d : (stdSimplex.{u}.obj ⦋0⦌) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.δ 1)
  have hd : d ≫ s = x' ≫ pullback.fst col F := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp x', Equiv.apply_symm_apply, ← hx₀]
    rfl
  have hd₀ : ∀ {Y : SSet.{u}} (φ : Δ[1] ⟶ Y),
      φ.app _ (stdSimplex.obj₀Equiv.symm 0) = SSet.yonedaEquiv (d ≫ φ) := by
    intro Y φ
    rw [SSet.yonedaEquiv_comp]
    exact congrArg (φ.app _) (by ext j; fin_cases j; rfl)
  have ht : ∀ i : Fin 2, i ≠ 0 → E ((s ≫ q ≫ g).app _ (stdSimplex.obj₀Equiv.symm i)) := by
    intro i hi
    obtain rfl : i = 1 := by omega
    refine Eq.mp (congrArg E ?_) hend
    change g.app _ (S.δ 0 (q.app _ e)) = g.app _ (q.app _ (s.app _ (stdSimplex.obj₀Equiv.symm 1)))
    refine congrArg (g.app _) ((NatTrans.naturality_apply q (SimplexCategory.δ 0).op e).symm.trans
      (congrArg (q.app _) ?_))
    exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => A.map θ.op e) (by decide)
  obtain ⟨z, hz, hzv⟩ := hx (s ≫ q ≫ g) ((pullback.snd col F).app _ x) ht (by
    rw [hd₀, reassoc_of% hd, ← hcol, pullback.condition_assoc, hF, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    rfl)
  have hc : s ≫ col = z ≫ F := by
    refine hQ _ _ (by rw [Category.assoc, Category.assoc, hcol, hF, hz])
      (fun i hi => by simpa only [Category.assoc, hcol] using ht i hi) (Or.inr ?_)
    rw [NatTrans.comp_app_apply z, hzv, hd₀, reassoc_of% hd, pullback.condition,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hy : (pullback.fst col F).app _ (SSet.yonedaEquiv (pullback.lift s z hc)) = e := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  refine ⟨_, ?_, hy, isLocallyCoCartesianEdge_pullback hcol hF hQ hR hx _ (by rw [hy]; exact hend)
    (by rw [hy]; exact he)⟩
  have hdy : d ≫ pullback.lift s z hc = x' := by
    refine pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, hd])
      (SSet.yonedaEquiv.injective ?_)
    rw [Category.assoc, pullback.lift_snd, ← hd₀, hzv, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
  calc (pullback col F).δ 1 (SSet.yonedaEquiv (pullback.lift s z hc))
      = SSet.yonedaEquiv (d ≫ pullback.lift s z hc) := by
        rw [← hd₀]
        conv_rhs => rw [← SSet.yonedaEquiv.symm_apply_apply (pullback.lift s z hc)]
        exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ =>
          (pullback col F).map θ.op (SSet.yonedaEquiv (pullback.lift s z hc))) (by decide)
    _ = x := by rw [hdy]; exact SSet.yonedaEquiv.apply_symm_apply x

end

end LanglandsSpectral
