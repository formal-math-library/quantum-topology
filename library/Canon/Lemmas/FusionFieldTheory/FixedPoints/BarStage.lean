/-
The stages of the universal space of a simplicial group by the number of distinct blocks.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Wedge
import Canon.Lemmas.HigherCat.UniversalSpaceFiller

/-!
# The bar stages of the universal space

A simplex of the universal space of a simplicial group `G` lies in the stage `q` when its tuple of
entries factors monotonically through `q + 1` entries. The stage `q + 1` is obtained from the
stage `q` by attaching `G ⊗ (G^{q+1} ⊗ Δ[q+1])` along the fat wedge and the boundary.

* `FusionFieldTheory.barStage G q`: the stage.
* `FusionFieldTheory.exists_extend_barStage`: extension of an equivariant map by one stage.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace FusionFieldTheory

open homotopyFixedPoints (universalSpace)

variable (G : SSet.{u}) [GrpObj G]

/-- The simplices of the universal space whose entries factor monotonically through `q + 1`
entries. -/
def barStage (q : ℕ) : (universalSpace G).Subcomplex where
  obj n := {x | ∃ (h : Fin (q + 1) → G.obj n) (α : Fin (n.unop.len + 1) →o Fin (q + 1)),
    ∀ i, x i = h (α i)}
  map {n m} θ := by
    rintro x ⟨h, α, hx⟩
    exact ⟨fun j => G.map θ (h j), α.comp θ.unop.toOrderHom,
      fun i => congrArg (G.map θ) (hx (θ.unop.toOrderHom i))⟩

omit [GrpObj G] in
/-- Each stage lies in the next one. -/
theorem barStage_le_succ (q : ℕ) : barStage G q ≤ barStage G (q + 1) := by
  rintro n x ⟨h, α, hx⟩
  refine ⟨fun j => h ⟨min j.1 q, by omega⟩,
    ⟨fun i => (α i).castSucc, fun a b hab => Fin.castSucc_le_castSucc_iff.2 (α.monotone hab)⟩,
    fun i => (hx i).trans (congrArg h (Fin.ext ?_))⟩
  change (α i).1 = min (α i).1 q
  have := (α i).2
  omega

omit [GrpObj G] in
/-- A simplex of dimension at most `q` lies in the stage `q`. -/
theorem mem_barStage_of_le {q : ℕ} {n : SimplexCategoryᵒᵖ} (hn : n.unop.len ≤ q)
    (x : (universalSpace G).obj n) : x ∈ (barStage G q).obj n := by
  refine ⟨fun j => x ⟨min j.1 n.unop.len, Nat.lt_succ_of_le (min_le_right _ _)⟩,
    ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩, fun a b hab => hab⟩,
    fun i => congrArg x (Fin.ext ?_)⟩
  exact (min_eq_left (Nat.le_of_lt_succ i.2)).symm

/-- Translation preserves the stages. -/
theorem smulApp_mem_barStage {q : ℕ} {n : SimplexCategoryᵒᵖ} (g : G.obj n)
    {x : (universalSpace G).obj n} (hx : x ∈ (barStage G q).obj n) :
    smulApp G (universalSpace G) g x ∈ (barStage G q).obj n := by
  obtain ⟨h, α, hh⟩ := hx
  exact ⟨fun j => mulApp G g (h j), α, fun i => congrArg (mulApp G g) (hh i)⟩

/-- The partial products of a tuple. -/
def barProd {n : SimplexCategoryᵒᵖ} {q : ℕ} (k : Fin q → G.obj n) : Fin (q + 1) → G.obj n :=
  Fin.induction (oneApp G n) fun i acc => mulApp G acc (k i)

/-- The first partial product is the unit. -/
theorem barProd_zero {n : SimplexCategoryᵒᵖ} {q : ℕ} (k : Fin q → G.obj n) :
    barProd G k 0 = oneApp G n :=
  rfl

/-- The recursion of the partial products. -/
theorem barProd_succ {n : SimplexCategoryᵒᵖ} {q : ℕ} (k : Fin q → G.obj n) (i : Fin q) :
    barProd G k i.succ = mulApp G (barProd G k i.castSucc) (k i) :=
  Fin.induction_succ _ _ i

/-- Simplicial operators commute with the partial products. -/
theorem map_barProd {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) {q : ℕ} (k : Fin q → G.obj n)
    (i : Fin (q + 1)) : G.map θ (barProd G k i) = barProd G (fun j => G.map θ (k j)) i := by
  induction i using Fin.induction with
  | zero => exact map_oneApp G θ
  | succ i ih => rw [barProd_succ, barProd_succ, HigherCat.map_mulApp, ih]

/-- The cell of the stage `q`: a tuple and a point of the simplex give the partial products at
the vertices. -/
def barMap (q : ℕ) : powSSet G q ⊗ (Δ[q] : SSet.{u}) ⟶ universalSpace G where
  app n := ↾fun z i => barProd G z.1 (SSet.stdSimplex.asOrderHom z.2 i)
  naturality n m θ := by
    ext z
    funext i
    exact (map_barProd G θ z.1 _).symm

variable {G}

/-- A value of the cell map. -/
theorem barMap_apply {q : ℕ} {n : SimplexCategoryᵒᵖ}
    (z : (powSSet G q ⊗ (Δ[q] : SSet.{u})).obj n) (i : Fin (n.unop.len + 1)) :
    (barMap G q).app n z i = barProd G z.1 (SSet.stdSimplex.asOrderHom z.2 i) :=
  rfl

/-- The part of the cell that lies in the previous stage is the fat wedge and the boundary. -/
theorem preimage_barStage (q : ℕ) :
    (barStage G q).preimage (barMap G (q + 1)) =
      SSet.Subcomplex.unionProd (fatWedge (oneApp G (op ⦋0⦌)) (q + 1)) ∂Δ[q + 1] := by
  ext n z
  refine Iff.trans ?_ (SSet.Subcomplex.mem_unionProd_iff _ _ z).symm
  have hone : ∀ i, z.1 i ∈ (vertexSubcomplex (oneApp G (op ⦋0⦌))).obj n ↔ z.1 i = oneApp G n :=
    fun i => by
      change G.map _ (oneApp G _) = _ ↔ _
      rw [map_oneApp]
      exact eq_comm
  constructor
  · rintro ⟨h, β, hx⟩
    by_cases hs : Function.Surjective (SSet.stdSimplex.asOrderHom z.2)
    · refine Or.inr ?_
      choose s hs' using hs
      obtain ⟨a, b, hab, hβ⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j => β (s j))
        (by simp only [Fintype.card_fin]; omega)
      wlog hlt : a < b generalizing a b with H
      · exact H b a hab.symm hβ.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
      have hsm : ∀ j j', j < j' → s j ≤ s j' := fun j j' hj => by
        by_contra hc
        have := (SSet.stdSimplex.asOrderHom z.2).monotone (not_le.1 hc).le
        rw [hs', hs'] at this
        exact absurd hj (not_lt.2 this)
      let i : Fin (q + 1) := ⟨a.1, by have := b.2; omega⟩
      have hi : i.castSucc = a := rfl
      have hib : i.succ ≤ b := by
        change a.1 + 1 ≤ b.1
        omega
      have h₁ : β (s i.castSucc) = β (s i.succ) := by
        refine le_antisymm (β.monotone (hsm _ _ i.castSucc_lt_succ)) ?_
        rw [hi, hβ]
        rcases eq_or_lt_of_le hib with e | e
        · rw [e]
        · exact β.monotone (hsm _ _ e)
      refine ⟨i, (hone i).2 (mulApp_left_cancel G (c := barProd G z.1 i.castSucc) ?_)⟩
      have e₁ := hx (s i.succ)
      have e₂ := hx (s i.castSucc)
      rw [barMap_apply, hs'] at e₁
      rw [barMap_apply, hs', h₁] at e₂
      refine Eq.trans ?_ (mulApp_oneApp G _).symm
      exact (barProd_succ G z.1 i).symm.trans (e₁.trans e₂.symm)
    · exact Or.inl hs
  · rintro (hs | ⟨i, hi⟩)
    · change ¬ Function.Surjective (SSet.stdSimplex.asOrderHom z.2) at hs
      simp only [Function.Surjective, not_forall, not_exists] at hs
      obtain ⟨j, hj⟩ := hs
      choose a' ha' using fun a => Fin.exists_succAbove_eq (hj a)
      refine ⟨fun t => barProd G z.1 (j.succAbove t), ⟨a', fun a b hab => ?_⟩,
        fun a => (barMap_apply z a).trans (congrArg (barProd G z.1) (ha' a).symm)⟩
      refine (Fin.strictMono_succAbove j).le_iff_le.1 ?_
      rw [ha', ha']
      exact (SSet.stdSimplex.asOrderHom z.2).monotone hab
    · refine ⟨fun t => barProd G z.1 (i.succ.succAbove t),
        (⟨i.predAbove, Fin.predAbove_right_monotone i⟩ : Fin (q + 2) →o Fin (q + 1)).comp
          (SSet.stdSimplex.asOrderHom z.2), fun a => ?_⟩
      refine (barMap_apply z a).trans ?_
      suffices key : ∀ t : Fin (q + 2),
          barProd G z.1 t = barProd G z.1 (i.succ.succAbove (i.predAbove t)) from
        key (SSet.stdSimplex.asOrderHom z.2 a)
      intro t
      by_cases ht : t = i.succ
      · subst ht
        rw [Fin.predAbove_succ_self, Fin.succAbove_of_castSucc_lt _ _ i.castSucc_lt_succ,
          barProd_succ G z.1 i, (hone i).1 hi, mulApp_oneApp]
      · congr 1
        refine Fin.ext ?_
        have ht' : t.1 ≠ i.1 + 1 := fun e => ht (Fin.ext e)
        rcases le_or_gt t.1 i.1 with h | h
        · rw [Fin.predAbove_of_le_castSucc _ _ h,
            Fin.succAbove_of_castSucc_lt _ _ (Nat.lt_succ_of_le h)]
          rfl
        · rw [Fin.predAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_le_castSucc _ _
            (by change i.1 + 1 ≤ t.1 - 1; omega)]
          change t.1 = t.1 - 1 + 1
          omega

/-- Every simplex of a stage is a translate of a value of its cell map. -/
theorem exists_smul_barMap {q : ℕ} {n : SimplexCategoryᵒᵖ} {x : (universalSpace G).obj n}
    (hx : x ∈ (barStage G q).obj n) :
    ∃ (g : G.obj n) (z : (powSSet G q ⊗ (Δ[q] : SSet.{u})).obj n),
      smulApp G (universalSpace G) g ((barMap G q).app n z) = x := by
  obtain ⟨h, α, hh⟩ := hx
  let k : Fin q → G.obj n := fun i => mulApp G (invApp G (h i.castSucc)) (h i.succ)
  refine ⟨h 0, (k, SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk α)), funext fun a => ?_⟩
  refine Eq.trans ?_ (hh a).symm
  change mulApp G (h 0) (barProd G k (α a)) = h (α a)
  generalize α a = t
  induction t using Fin.induction with
  | zero => rw [barProd_zero, mulApp_oneApp]
  | succ t ih => rw [barProd_succ, ← mulApp_assoc, ih, ← mulApp_assoc, mulApp_invApp, oneApp_mulApp]

/-- Outside the previous stage the representation as a translate of a value of the cell map is
unique. -/
theorem smul_barMap_inj {q : ℕ} {n : SimplexCategoryᵒᵖ} {g g' : G.obj n}
    {z z' : (powSSet G (q + 1) ⊗ (Δ[q + 1] : SSet.{u})).obj n}
    (h : smulApp G (universalSpace G) g ((barMap G (q + 1)).app n z) =
      smulApp G (universalSpace G) g' ((barMap G (q + 1)).app n z'))
    (hz : (barMap G (q + 1)).app n z ∉ (barStage G q).obj n) : g = g' ∧ z = z' := by
  have hz' : (barMap G (q + 1)).app n z' ∉ (barStage G q).obj n := fun hm => hz (by
    have := smulApp_mem_barStage G (mulApp G (invApp G g) g') hm
    rwa [mulApp_smulApp, ← h, ← mulApp_smulApp, invApp_mulApp, oneApp_smulApp] at this)
  have good : ∀ w : (powSSet G (q + 1) ⊗ (Δ[q + 1] : SSet.{u})).obj n,
      (barMap G (q + 1)).app n w ∉ (barStage G q).obj n →
        Function.Surjective (SSet.stdSimplex.asOrderHom w.2) ∧ ∀ i, w.1 i ≠ oneApp G n := by
    intro w hw
    have hw' : w ∉ (SSet.Subcomplex.unionProd (fatWedge (oneApp G (op ⦋0⦌)) (q + 1))
        ∂Δ[q + 1]).obj n := fun hm => hw (by rw [← preimage_barStage] at hm; exact hm)
    have hw'' := not_or.1 fun hm => hw' ((SSet.Subcomplex.mem_unionProd_iff _ _ w).2 hm)
    exact ⟨not_not.1 hw''.1, fun i hi => hw''.2 ⟨i, (map_oneApp G _).trans hi.symm⟩⟩
  obtain ⟨hs, hk⟩ := good z hz
  obtain ⟨hs', hk'⟩ := good z' hz'
  set α := SSet.stdSimplex.asOrderHom z.2 with hα
  set α' := SSet.stdSimplex.asOrderHom z'.2 with hα'
  have e : ∀ a, mulApp G g (barProd G z.1 (α a)) = mulApp G g' (barProd G z'.1 (α' a)) :=
    fun a => congrFun h a
  have hzero : ∀ β : Fin (n.unop.len + 1) →o Fin (q + 2), Function.Surjective β → β 0 = 0 :=
    fun β hβ => by
      obtain ⟨a, ha⟩ := hβ 0
      exact le_antisymm (ha ▸ β.monotone (Fin.zero_le a)) (Fin.zero_le _)
  have hstep : ∀ (β : Fin (n.unop.len + 1) →o Fin (q + 2)), Function.Surjective β →
      ∀ i : Fin n.unop.len, β i.succ = β i.castSucc ∨
        ∃ t : Fin (q + 1), β i.castSucc = t.castSucc ∧ β i.succ = t.succ := by
    intro β hβ i
    have hle : β i.castSucc ≤ β i.succ := β.monotone i.castSucc_lt_succ.le
    rcases eq_or_lt_of_le hle with e | e
    · exact Or.inl e.symm
    refine Or.inr ⟨⟨(β i.castSucc).1, by have := (β i.succ).2; omega⟩, rfl, Fin.ext ?_⟩
    obtain ⟨a, ha⟩ := hβ ⟨(β i.castSucc).1 + 1, by have := (β i.succ).2; omega⟩
    have hav : (β a).1 = (β i.castSucc).1 + 1 := congrArg Fin.val ha
    change (β i.succ).1 = (β i.castSucc).1 + 1
    rcases le_or_gt a i.castSucc with hai | hai
    · have := β.monotone hai
      exact absurd hav (by simp only [Fin.le_def] at this ⊢; omega)
    · have := β.monotone (show i.succ ≤ a from hai)
      simp only [Fin.le_def] at this
      omega
  have hαα : ∀ a, α a = α' a := by
    intro a
    induction a using Fin.induction with
    | zero => rw [hzero α hs, hzero α' hs']
    | succ i ih =>
      have e₀ := e i.castSucc
      have e₁ := e i.succ
      rcases hstep α hs i with r | ⟨t, r₀, r₁⟩ <;> rcases hstep α' hs' i with r' | ⟨t', r₀', r₁'⟩
      · rw [r, r', ih]
      · refine absurd ?_ (hk' t')
        rw [r₁', r, barProd_succ G z'.1 t', e₀, r₀', ← mulApp_assoc] at e₁
        exact mulApp_left_cancel G (e₁.symm.trans (mulApp_oneApp G _).symm)
      · refine absurd ?_ (hk t)
        rw [r₁, r', barProd_succ G z.1 t, ← e₀, r₀, ← mulApp_assoc] at e₁
        exact mulApp_left_cancel G (e₁.trans (mulApp_oneApp G _).symm)
      · rw [r₁, r₁', Fin.succ_inj]
        exact Fin.castSucc_injective _ (r₀.symm.trans (ih.trans r₀'))
  obtain rfl : g = g' := by
    have := e 0
    rwa [hzero α hs, hzero α' hs', barProd_zero G z.1, barProd_zero G z'.1, mulApp_oneApp,
      mulApp_oneApp] at this
  refine ⟨rfl, Prod.ext (funext fun t => ?_) ?_⟩
  · have hb : ∀ j, barProd G z.1 j = barProd G z'.1 j := fun j => by
      obtain ⟨a, rfl⟩ := hs j
      have := e a
      rw [← hαα a] at this
      exact mulApp_left_cancel G this
    have := hb t.succ
    rw [barProd_succ G z.1 t, barProd_succ G z'.1 t, ← hb t.castSucc] at this
    exact mulApp_left_cancel G this
  · exact SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hαα)))

variable {Y : SSet.{u}} [ModObj G Y]

/-- A map on a stage of the universal space commutes with the action. -/
def BarEquivariant {q : ℕ} (f : (barStage G q : SSet.{u}) ⟶ Y) : Prop :=
  ∀ (n : SimplexCategoryᵒᵖ) (g : G.obj n) (x : (barStage G q : SSet.{u}).obj n),
    f.app n ⟨smulApp G (universalSpace G) g x.1, smulApp_mem_barStage G g x.2⟩ =
      smulApp G Y g (f.app n x)

/-- An equivariant map on a stage extends to the next stage along any map of the cell that
agrees with it on the part of the cell in the stage. -/
theorem exists_extend_barStage {q : ℕ} (f : (barStage G q : SSet.{u}) ⟶ Y) (hf : BarEquivariant f)
    (ψ : powSSet G (q + 1) ⊗ (Δ[q + 1] : SSet.{u}) ⟶ Y)
    (hψ : ((barStage G q).preimage (barMap G (q + 1))).ι ≫ ψ =
      (barStage G q).fromPreimage (barMap G (q + 1)) ≫ f) :
    ∃ f' : (barStage G (q + 1) : SSet.{u}) ⟶ Y, BarEquivariant f' ∧
      SSet.Subcomplex.homOfLE (barStage_le_succ G q) ≫ f' = f := by
  choose g z hgz using fun (n : SimplexCategoryᵒᵖ) (x : (barStage G (q + 1) : SSet.{u}).obj n) =>
    exists_smul_barMap x.2
  let F : ∀ n, (barStage G (q + 1) : SSet.{u}).obj n → Y.obj n :=
    fun n x => smulApp G Y (g n x) (ψ.app n (z n x))
  have hψ' : ∀ n (w : (powSSet G (q + 1) ⊗ (Δ[q + 1] : SSet.{u})).obj n)
      (hw : (barMap G (q + 1)).app n w ∈ (barStage G q).obj n), ψ.app n w = f.app n ⟨_, hw⟩ :=
    fun n w hw => congrArg (fun φ : (((barStage G q).preimage (barMap G (q + 1)) :
      (powSSet G (q + 1) ⊗ (Δ[q + 1] : SSet.{u})).Subcomplex) : SSet.{u}) ⟶ Y =>
        φ.app n ⟨w, hw⟩) hψ
  have key : ∀ n (x : (barStage G (q + 1) : SSet.{u}).obj n) (a : G.obj n)
      (w : (powSSet G (q + 1) ⊗ (Δ[q + 1] : SSet.{u})).obj n),
      smulApp G (universalSpace G) a ((barMap G (q + 1)).app n w) = x.1 →
        F n x = smulApp G Y a (ψ.app n w) := by
    intro n x a w hw
    by_cases hm : (barMap G (q + 1)).app n w ∈ (barStage G q).obj n
    · have hm' : (barMap G (q + 1)).app n (z n x) ∈ (barStage G q).obj n := by
        have := smulApp_mem_barStage G (mulApp G (invApp G (g n x)) a) hm
        rwa [mulApp_smulApp, hw, ← hgz n x, ← mulApp_smulApp, invApp_mulApp,
          oneApp_smulApp] at this
      change smulApp G Y (g n x) (ψ.app n (z n x)) = _
      rw [hψ' n _ hm, hψ' n _ hm']
      exact (hf n (g n x) ⟨_, hm'⟩).symm.trans
        ((congrArg (f.app n) (Subtype.ext ((hgz n x).trans hw.symm))).trans (hf n a ⟨_, hm⟩))
    · obtain ⟨e₁, e₂⟩ := smul_barMap_inj (hw.trans (hgz n x).symm) hm
      rw [e₁, e₂]
  let f' : (barStage G (q + 1) : SSet.{u}) ⟶ Y :=
    { app := fun n => ↾F n
      naturality := fun n m θ => by
        ext x
        refine (key m _ (G.map θ (g n x))
          ((powSSet G (q + 1) ⊗ (Δ[q + 1] : SSet.{u})).map θ (z n x)) ?_).trans ?_
        · rw [NatTrans.naturality_apply (barMap G (q + 1)) θ, ← map_smulApp, hgz]
          rfl
        · rw [NatTrans.naturality_apply ψ θ, ← map_smulApp]
          rfl }
  refine ⟨f', fun n a x => ?_, ?_⟩
  · refine (key n _ (mulApp G a (g n x)) (z n x) ?_).trans ?_
    · rw [mulApp_smulApp, hgz]
    · exact mulApp_smulApp G Y a _ _
  · ext n x
    let x' : (barStage G (q + 1) : SSet.{u}).obj n := ⟨x.1, barStage_le_succ G q n x.2⟩
    change F n x' = f.app n x
    have hm : (barMap G (q + 1)).app n (z n x') ∈ (barStage G q).obj n := by
      have := smulApp_mem_barStage G (invApp G (g n x')) x.2
      rwa [show x.1 = x'.1 from rfl, ← hgz n x', ← mulApp_smulApp, invApp_mulApp,
        oneApp_smulApp] at this
    change smulApp G Y (g n x') (ψ.app n (z n x')) = f.app n x
    rw [hψ' n _ hm]
    exact (hf n (g n x') ⟨_, hm⟩).symm.trans (congrArg (f.app n) (Subtype.ext (hgz n x')))

end FusionFieldTheory
