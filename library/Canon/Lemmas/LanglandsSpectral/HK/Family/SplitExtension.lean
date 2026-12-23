import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.MarkedSubcomplexExtension
import Canon.Lemmas.LanglandsSpectral.HK.Family.SplitStarExtension

/-!
# Extension from the parts split at a level

Sections over the points of a region split at a level `k`, coCartesian where the level stays,
extend to all points over the parts.  They extend to the parts of level at most `k`; the other
points lie over parts ending above `k`, from which the move that raises the first level and the
level to `k` leads back into the region.

## Main results

* `LanglandsSpectral.IsPartsSection.exists_extension_of_raise`
* `LanglandsSpectral.IsPartsSection.exists_extension`
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
variable {B B' C E : SSet.{w}} {q : C ⟶ nerve (SubOperation π σ) ⊗ B'} {ρ : B' ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} {D : Set (B' _⦋1⦌)} {k : Fin (n + 1)}

/-- The parts that end at `k` or above. -/
abbrev highParts (k : Fin (n + 1)) : Set (SubOperation π σ) :=
  {x | k ≤ x.last}

/-- The last part of a simplex outside the parts of level at most `k` has level above `k`. -/
theorem lt_level_of_notMem_low {d : SimplexCategoryᵒᵖ} (x : C.obj d)
    (hx : x ∉ (pointsOverParts q (lowParts k)).obj d) :
    k < ((q.app d x).1.obj (Fin.last _)).level :=
  not_le.1 fun h => hx fun i => (((q.app d x).1.map (homOfLE (Fin.le_last i))).level_le).trans h

/-- A simplex outside the parts of level at most `k` lies over parts that end above it. -/
theorem mem_highParts_of_notMem_low {d : SimplexCategoryᵒᵖ} (x : C.obj d)
    (hx : x ∉ (pointsOverParts q (lowParts k)).obj d) :
    x ∈ (pointsOverParts q (highParts k)).obj d := fun i =>
  ((lt_level_of_notMem_low x hx).le.trans ((q.app d x).1.obj (Fin.last _)).le_last).trans
    ((q.app d x).1.map (homOfLE (Fin.le_last i))).last_le

/-- Two simplices of parts whose parts are connected by maps that keep the level and the output
have the same positions. -/
theorem toFinPtd_app_eq {d : SimplexCategoryᵒᵖ} (a b : (nerve (SubOperation π σ)).obj d)
    (h : ∀ i, ∃ _ : a.obj i ⟶ b.obj i,
      (a.obj i).level = (b.obj i).level ∧ (a.obj i).last = (b.obj i).last) :
    (nerveMap (SubOperation.toFinPtd σ) : _ ⟶ NFin.{w}).app d a =
      (nerveMap (SubOperation.toFinPtd σ) : _ ⟶ NFin.{w}).app d b := by
  choose f hlev hlast using h
  choose e he using fun i => toFinPtd_map_of_eq (f i) (hlev i) (hlast i)
  refine CategoryTheory.Functor.ext e fun i j φ => ?_
  change (SubOperation.toFinPtd σ).map (a.map φ) =
    eqToHom (e i) ≫ (SubOperation.toFinPtd σ).map (b.map φ) ≫ eqToHom (e j).symm
  have hsq : a.map φ ≫ f j = f i ≫ b.map φ :=
    Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  rw [← Category.assoc, ← he i, ← Functor.map_comp, ← hsq, Functor.map_comp, he j,
    Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Where the levels are at least `k`, the raised points stay over the same positions. -/
theorem partsBase_raise_eq
    {H : (pointsOverParts q (highParts k) : SSet.{w}) ⊗ Δ[1] ⟶ C}
    (hH : IsMoveLift q (isMove_raiseMap (k := k)) H) {d : SimplexCategoryᵒᵖ}
    (z : (pointsOverParts q (highParts k) : SSet.{w}).obj d)
    (t t' : (Δ[1] : SSet.{w}).obj d) (ht' : ∀ i, stdSimplex.asOrderHom t' i = 1)
    (hz : ∀ i, k ≤ ((q.app d z.1).1.obj i).level) :
    (partsBase q ρ).app d (H.app d (z, t)) = (partsBase q ρ).app d (H.app d (z, t')) := by
  refine Prod.ext ?_ ?_
  · exact congrArg (ρ.app d) ((hH.snd_app (z, t)).trans (hH.snd_app (z, t')).symm)
  · refine toFinPtd_app_eq (q.app d (H.app d (z, t))).1 (q.app d (H.app d (z, t'))).1 fun i => ?_
    have h₀ : (q.app d (H.app d (z, t))).1.obj i = _ := hH.obj_app (z, t) i
    have h₁ : (q.app d (H.app d (z, t'))).1.obj i = _ := hH.obj_app (z, t') i
    rw [h₀, h₁]
    change ∃ _ : moveObj raiseMap _ (stdSimplex.asOrderHom t i) ⟶
      moveObj raiseMap _ (stdSimplex.asOrderHom t' i), _
    rw [ht' i]
    let y : (highParts k : Set (SubOperation π σ)) := ⟨(q.app d z.1).1.obj i, z.2 i⟩
    refine ⟨(isMove_raiseMap.nonempty_hom (x := y) (y := y) (𝟙 _) (Fin.le_last _)).some, ?_⟩
    rw [moveObj_one, moveObj]
    split_ifs
    · exact ⟨(max_eq_left (hz i)).symm, rfl⟩
    · exact ⟨rfl, rfl⟩

/-- The raised end of a level edge is a level edge. -/
theorem raise_mem_levelMarking
    {H : (pointsOverParts q (highParts k) : SSet.{w}) ⊗ Δ[1] ⟶ C}
    (hH : IsMoveLift q (isMove_raiseMap (k := k)) H)
    (e : (pointsOverParts q (highParts k) : SSet.{w}) _⦋1⦌) (t : (Δ[1] : SSet.{w}) _⦋1⦌)
    (he : e.1 ∈ levelMarking q D) (hk : k ≤ ((q.app _ e.1).1.obj 0).level) :
    H.app _ (e, t) ∈ levelMarking q D := by
  have hlev : ∀ i, ((q.app _ (H.app _ (e, t))).1.obj i).level =
      ((q.app _ e.1).1.obj i).level := fun i => by
    refine (congrArg SubOperation.level (hH.obj_app (e, t) i)).trans ?_
    rw [moveObj]
    split_ifs
    · rfl
    · have hi : k ≤ ((q.app _ e.1).1.obj i).level := by
        fin_cases i
        · exact hk
        · exact hk.trans he.1.le
      exact max_eq_left hi
  refine ⟨(hlev 0).trans (Eq.trans he.1 (hlev 1).symm), ?_⟩
  exact (congrArg (· ∈ D) (hH.snd_app (e, t))).mpr he.2

variable [Quasicategory B]

/-- The transport along the lifted move, over the base and equal to the values of `f` where those
are given and at the end: its components at the levels from `k` on are invertible. -/
theorem IsPartsSection.exists_raiseHomotopy (hp : InnerFibration p)
    (hD : ∀ t, B'.σ 0 t ∈ D) {U : C.Subcomplex} (hlow : pointsOverParts q (lowParts k) ≤ U)
    {H : (pointsOverParts q (highParts k) : SSet.{w}) ⊗ Δ[1] ⟶ C}
    (hH : IsMoveLift q (isMove_raiseMap (k := k)) H)
    (hU : ∀ (d : SimplexCategoryᵒᵖ) (x : ((pointsOverParts q (highParts k) : SSet.{w}) ⊗
      Δ[1]).obj d),
      x.1.1 ∈ U.obj d → H.app d x ∈ U.obj d)
    (hU₁ : ∀ (d : SimplexCategoryᵒᵖ) (x : ((pointsOverParts q (highParts k) : SSet.{w}) ⊗
      Δ[1]).obj d),
      (∀ i, stdSimplex.asOrderHom x.2 i = 1) → H.app d x ∈ U.obj d)
    {f : (U : SSet.{w}) ⟶ E} (hf : IsPartsSection q ρ p D f) :
    ∃ l : Δ[1] ⊗ (pointsOverParts q (highParts k) : SSet.{w}) ⟶ E,
      l ≫ p = lift (snd _ _) (fst _ _) ≫ H ≫ partsBase q ρ ∧
      (∀ (d : SimplexCategoryᵒᵖ) (z : (pointsOverParts q (highParts k) : SSet.{w}).obj d)
        (t : (Δ[1] : SSet.{w}).obj d) (hz : z.1 ∈ U.obj d),
          l.app d (t, z) = f.app d ⟨H.app d (z, t), hU d (z, t) hz⟩) ∧
      (∀ (d : SimplexCategoryᵒᵖ) (z : (pointsOverParts q (highParts k) : SSet.{w}).obj d)
        (t : (Δ[1] : SSet.{w}).obj d) (ht : ∀ i, stdSimplex.asOrderHom t i = 1),
          l.app d (t, z) = f.app d ⟨H.app d (z, t), hU₁ d (z, t) ht⟩) ∧
      ∀ u : (pointsOverParts q (highParts k) : SSet.{w}) _⦋0⦌,
        k ≤ ((q.app _ u.1).1.obj 0).level →
        IsCoCartesianEdge p (l.app _ (stdSimplex.objEquiv.symm (𝟙 _),
          (pointsOverParts q (highParts k) : SSet.{w}).σ 0 u)) ∧
        E.IsInvertibleEdge (l.app _ (stdSimplex.objEquiv.symm (𝟙 _),
          (pointsOverParts q (highParts k) : SSet.{w}).σ 0 u)) := by
  have := quasicategory_tensor_NFin B
  have := hp
  have : Quasicategory E := quasicategory_of_innerFibration p
  let P : SSet.{w} := (pointsOverParts q (highParts k) : SSet.{w})
  let Hm : Δ[1] ⊗ P ⟶ C := lift (snd _ _) (fst _ _) ≫ H
  let v := Hm ≫ partsBase q ρ
  let t₁ : (Δ[1] : SSet.{w}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let toU : P ⟶ (U : SSet.{w}) := Subcomplex.lift (lift (SSet.const t₁) (𝟙 P) ≫ Hm)
    (by rintro d _ ⟨x, rfl⟩; exact hU₁ d _ fun _ => rfl)
  let w : P ⟶ E := toU ≫ f
  have hw : ∀ {d : SimplexCategoryᵒᵖ} (z : P.obj d), p.app d (w.app d z) =
      v.app d ((SSet.const t₁ : P ⟶ Δ[1]).app d z, z) := fun {d} z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hf.comp d) (toU.app d z)
  let U' : P.Subcomplex := U.preimage (pointsOverParts q (highParts k)).ι
  let V : P.Subcomplex := ⨆ u : {u : P _⦋0⦌ // u.1 ∉ U.obj _}, Subcomplex.ofSimplex u.1
  have hV : ∀ {d : SimplexCategoryᵒᵖ} {z : P.obj d}, z ∈ V.obj d →
      ∀ i : Fin (d.unop.len + 1), ∃ u : P _⦋0⦌, u.1 ∉ U.obj _ ∧
        P.map (SimplexCategory.const ⦋0⦌ d.unop i).op z = u ∧
        (q.app d z.1).1.obj i = (q.app _ u.1).1.obj 0 := by
    intro d z hz i
    simp only [V, Subfunctor.iSup_obj, Set.mem_iUnion] at hz
    obtain ⟨⟨u, hu⟩, hz⟩ := hz
    obtain ⟨θ, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hz
    refine ⟨u, hu, ?_, (obj_map q θ.op u.1 i).trans ?_⟩
    · rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim
        (SimplexCategory.const ⦋0⦌ d.unop i ≫ θ) (𝟙 _), op_id, Functor.map_id_apply]
    · exact congrArg (q.app _ u.1).1.obj (Subsingleton.elim (α := Fin 1) _ _)
  have hdis : ∀ {d : SimplexCategoryᵒᵖ} {z : P.obj d}, z ∈ U'.obj d → z ∉ V.obj d :=
    fun {d z} hzU hzV => by
      obtain ⟨u, hu, hzu, -⟩ := hV hzV 0
      exact hu (congrArg (fun y : P _⦋0⦌ => y.1 ∈ U.obj _) hzu ▸ U.map _ hzU)
  have hlevel : ∀ u : P _⦋0⦌, u.1 ∉ U.obj _ → k ≤ ((q.app _ u.1).1.obj 0).level := fun u hu =>
    (lt_level_of_notMem_low u.1 fun h => hu (hlow _ h)).le.trans
      (le_of_eq (congrArg (fun i => ((q.app _ u.1).1.obj i).level)
        (Subsingleton.elim (α := Fin 1) _ _)))
  let RU : (Δ[1] ⊗ P).Subcomplex := U'.preimage (snd _ _)
  let RV : (Δ[1] ⊗ P).Subcomplex := V.preimage (snd _ _)
  obtain ⟨K, hKU, hKV⟩ := exists_desc_sup RU RV
    (Subcomplex.lift (RU.ι ≫ Hm) (by rintro d _ ⟨x, rfl⟩; exact hU d (x.1.2, x.1.1) x.2) ≫ f)
    (RV.ι ≫ snd _ _ ≫ w) fun d x h h' => absurd h' (hdis h)
  let A : P.Subcomplex := U' ⊔ V
  let g : Δ[1] ⊗ (A : SSet.{w}) ⟶ E :=
    Subcomplex.lift (Δ[1] ◁ A.ι) (B := RU ⊔ RV)
      (by rintro d _ ⟨x, rfl⟩; exact x.2.2) ≫ K
  have hA : ∀ u : P _⦋0⦌, u ∈ A.obj (op ⦋0⦌) := fun u => by
    by_cases hu : u.1 ∈ U.obj _
    · exact Or.inl hu
    · refine Or.inr ?_
      simp only [V, Subfunctor.iSup_obj, Set.mem_iUnion]
      exact ⟨⟨u, hu⟩, Subcomplex.mem_ofSimplex_obj _⟩
  -- the components at points of level at least `k`
  let s₀₁ : (Δ[1] : SSet.{w}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hcomp : ∀ u : P _⦋0⦌, k ≤ ((q.app _ u.1).1.obj 0).level →
      IsCoCartesianEdge p (g.app _ (s₀₁, (A : SSet.{w}).σ 0 ⟨u, hA u⟩)) ∧
      E.IsInvertibleEdge (g.app _ (s₀₁, (A : SSet.{w}).σ 0 ⟨u, hA u⟩)) := by
    intro u hu
    have hzl : ∀ i, k ≤ ((q.app _ (P.σ 0 u).1).1.obj i).level := fun i => by
      change k ≤ ((q.app _ (C.map (SimplexCategory.σ 0).op u.1)).1.obj i).level
      rw [obj_map]
      exact hu.trans (le_of_eq (congrArg (fun i => ((q.app _ u.1).1.obj i).level)
        (Subsingleton.elim (α := Fin 1) _ _)))
    have hco : IsCoCartesianEdge p (g.app _ (s₀₁, (A : SSet.{w}).σ 0 ⟨u, hA u⟩)) ∧
        p.app _ (g.app _ (s₀₁, (A : SSet.{w}).σ 0 ⟨u, hA u⟩)) =
          v.app _ ((Δ[1] : SSet.{w}).σ 0 t₁, P.σ 0 u) := by
      by_cases huU : u.1 ∈ U.obj _
      · have hm : P.σ 0 u ∈ U'.obj _ := U.map _ huU
        have he : g.app _ (s₀₁, (A : SSet.{w}).σ 0 ⟨u, hA u⟩) =
            f.app _ ⟨H.app _ (P.σ 0 u, s₀₁), hU _ _ hm⟩ := hKU _ (s₀₁, P.σ 0 u) hm
        rw [he]
        refine ⟨hf.edge _ (raise_mem_levelMarking hH (P.σ 0 u) s₀₁ ⟨?_, ?_⟩ (hzl 0)), ?_⟩
        · change ((q.app _ (C.σ 0 u.1)).1.obj 0).level = ((q.app _ (C.σ 0 u.1)).1.obj 1).level
          rw [σ_naturality_apply q]
          rfl
        · change (q.app _ (C.σ 0 u.1)).2 ∈ D
          rw [σ_naturality_apply q]
          exact hD _
        · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hf.comp _) _).trans
            (partsBase_raise_eq hH (P.σ 0 u) s₀₁ _ (fun _ => rfl) hzl)
      · have hm : P.σ 0 u ∈ V.obj _ := by
          simp only [V, Subfunctor.iSup_obj, Set.mem_iUnion]
          exact ⟨⟨u, huU⟩, (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩⟩
        have he : g.app _ (s₀₁, (A : SSet.{w}).σ 0 ⟨u, hA u⟩) = w.app _ (P.σ 0 u) :=
          hKV _ (s₀₁, P.σ 0 u) hm
        rw [he]
        refine ⟨isCoCartesianEdge_app_σ hp w u, (hw _).trans ?_⟩
        exact congrArg (fun t => v.app _ (t, P.σ 0 u)) (SSet.stdSimplex.ext _ _ fun _ => rfl)
    refine ⟨hco.1, IsCoCartesianEdge.isInvertibleEdge_of_base hp (Edge.mk' _) hco.1 ?_⟩
    refine (congrArg (fun b => (B ⊗ NFin.{w}).IsInvertibleEdge b)
      (hco.2.trans (σ_naturality_apply v 0 ((t₁, u) : (Δ[1] ⊗ P) _⦋0⦌)))).mpr ?_
    exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
  obtain ⟨l, hlA, hl₁, hlv⟩ := exists_lift_homotopy_one (p := p) A hA g w v (by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ ?_)
      rintro ⟨z, hz | hz⟩
      · exact hKU d ((SSet.const t₁ : P ⟶ Δ[1]).app d z, z) hz
      · exact hKV d ((SSet.const t₁ : P ⟶ Δ[1]).app d z, z) hz)
    (by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ ?_)
      rintro ⟨t, z, hz | hz⟩
      · exact (congrArg (p.app d) (hKU d (t, z) hz)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hf.comp d) _)
      · refine (congrArg (p.app d) (hKV d (t, z) hz)).trans ((hw z).trans ?_)
        refine (partsBase_raise_eq hH z t ((SSet.const t₁ : P ⟶ Δ[1]).app d z) (fun _ => rfl)
          fun i => ?_).symm
        obtain ⟨u, hu, -, hzu⟩ := hV hz i
        rw [hzu]
        exact hlevel u hu)
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => hw z))
    (fun m b _ hbA => by
      let u : P _⦋0⦌ := P.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b
      have hu : k ≤ ((q.app _ u.1).1.obj 0).level := by
        refine (lt_level_of_notMem_low b.1 fun h => hbA (Or.inl (hlow _ h))).le.trans ?_
        refine le_of_eq (congrArg SubOperation.level ?_)
        exact (obj_map q (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b.1 0).symm
      obtain ⟨I⟩ := (hcomp u hu).2
      exact ⟨I.ofEq ((SSet.yonedaEquiv_comp _ g).trans
        (congrArg (fun z => g.app _ z) (yonedaEquiv_lift_id_const _))).symm⟩)
  refine ⟨l, hlv.trans (Category.assoc _ _ _), fun d z t hz => ?_, fun d z t ht => ?_,
    fun u hu => ?_⟩
  · refine Eq.trans ?_ (hKU d (t, z) hz)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hlA d)
      ((t, ⟨z, Or.inl hz⟩) : (Δ[1] ⊗ (A : SSet.{w})).obj d)
  · obtain rfl : t = (SSet.const t₁ : P ⟶ Δ[1]).app d z :=
      SSet.stdSimplex.ext _ _ fun i => ht i
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hl₁ d) z
  · have he : l.app _ (s₀₁, P.σ 0 u) = g.app _ (s₀₁, (A : SSet.{w}).σ 0 ⟨u, hA u⟩) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hlA (op ⦋1⦌))
        ((s₀₁, (A : SSet.{w}).σ 0 ⟨u, hA u⟩) : (Δ[1] ⊗ (A : SSet.{w})) _⦋1⦌)
    rw [he]
    exact hcomp u hu

/-- **Extension by raising the level.** A section on a region that contains the parts of level at
most `k` and is kept by a lift of the move raising levels to `k`, which ends in it, extends to
all points. -/
theorem IsPartsSection.exists_extension_of_raise (hp : InnerFibration p)
    (hD : ∀ t, B'.σ 0 t ∈ D) {U : C.Subcomplex} (hlow : pointsOverParts q (lowParts k) ≤ U)
    {H : (pointsOverParts q (highParts k) : SSet.{w}) ⊗ Δ[1] ⟶ C}
    (hH : IsMoveLift q (isMove_raiseMap (k := k)) H)
    (hU : ∀ (d : SimplexCategoryᵒᵖ) (x : ((pointsOverParts q (highParts k) : SSet.{w}) ⊗
      Δ[1]).obj d),
      x.1.1 ∈ U.obj d → H.app d x ∈ U.obj d)
    (hU₁ : ∀ (d : SimplexCategoryᵒᵖ) (x : ((pointsOverParts q (highParts k) : SSet.{w}) ⊗
      Δ[1]).obj d),
      (∀ i, stdSimplex.asOrderHom x.2 i = 1) → H.app d x ∈ U.obj d)
    {f : (U : SSet.{w}) ⟶ E} (hf : IsPartsSection q ρ p D f) :
    ∃ F : C ⟶ E, F ≫ p = partsBase q ρ ∧
      (∀ e ∈ levelMarking q D, IsCoCartesianEdge p (F.app _ e)) ∧ U.ι ≫ F = f := by
  have := quasicategory_tensor_NFin B
  obtain ⟨l, hlp, hlU, hl₁, hl⟩ := hf.exists_raiseHomotopy hp hD hlow hH hU hU₁
  let P : SSet.{w} := (pointsOverParts q (highParts k) : SSet.{w})
  let t₀ : (Δ[1] : SSet.{w}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let t₁ : (Δ[1] : SSet.{w}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let F₁ : P ⟶ E := lift (SSet.const t₀) (𝟙 P) ≫ l
  have hstart : ∀ {d : SimplexCategoryᵒᵖ} (z : P.obj d),
      H.app d (z, (SSet.const t₀ : P ⟶ Δ[1]).app d z) = z.1 := fun {d} z =>
    hH.app_zero (z, _) fun _ => rfl
  obtain ⟨F₂, hF₂U, hF₂P⟩ := exists_desc_sup U (pointsOverParts q (highParts k)) f F₁
    fun d x hx hx' => by
      refine ((congrArg (fun a => f.app d a) (Subtype.ext (hstart ⟨x, hx'⟩).symm)).trans
        (hlU d ⟨x, hx'⟩ _ hx).symm)
  have hcover : ∀ {d : SimplexCategoryᵒᵖ} (x : C.obj d),
      x ∈ (U ⊔ pointsOverParts q (highParts k)).obj d := fun {d} x => by
    by_cases hx : x ∈ (pointsOverParts q (lowParts k)).obj d
    · exact Or.inl (hlow _ hx)
    · exact Or.inr (mem_highParts_of_notMem_low x hx)
  refine ⟨Subcomplex.lift (𝟙 C) (fun d x _ => hcover x) ≫ F₂, ?_, fun e he => ?_, ?_⟩
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    change p.app d (F₂.app d ⟨x, hcover x⟩) = (partsBase q ρ).app d x
    rcases hcover x with hx | hx
    · exact (congrArg (p.app d) (hF₂U d x hx)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hf.comp d) ⟨x, hx⟩)
    · refine (congrArg (p.app d) (hF₂P d x hx)).trans ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hlp d) _).trans ?_
      exact congrArg ((partsBase q ρ).app d) (hstart ⟨x, hx⟩)
  · change IsCoCartesianEdge p (F₂.app _ ⟨e, hcover e⟩)
    by_cases heU : e ∈ U.obj _
    · exact (congrArg (IsCoCartesianEdge p) (hF₂U _ e heU)).mpr (hf.edge ⟨e, heU⟩ he)
    have hlt := lt_level_of_notMem_low e fun h => heU (hlow _ h)
    have hk : ∀ i : Fin 2, k ≤ ((q.app _ e).1.obj i).level := fun i => by
      fin_cases i
      · exact hlt.le.trans he.1.ge
      · exact hlt.le
    let z : P _⦋1⦌ := ⟨e, mem_highParts_of_notMem_low e fun h => heU (hlow _ h)⟩
    refine (congrArg (IsCoCartesianEdge p) (hF₂P _ e z.2)).mpr ?_
    have hδ : ∀ j, k ≤ ((q.app _ (P.δ j z).1).1.obj 0).level := fun j =>
      (hk _).trans (le_of_eq (congrArg SubOperation.level
        (obj_map q (SimplexCategory.δ j).op e 0).symm))
    have h := isCoCartesianEdge_end_zero hp l z (hl _ (hδ 1)).1 (hl _ (hδ 0)).2
      ((congrArg (IsCoCartesianEdge p) (hl₁ _ z ((Δ[1] : SSet.{w}).σ 0 t₁) fun _ => rfl)).mpr
        (hf.edge _ (raise_mem_levelMarking hH z _ he (hk 0))))
    exact (congrArg (fun t => IsCoCartesianEdge p (l.app _ (t, z)))
      (const_app_one (A := P) t₀ z).symm).mp h
  · ext d x
    exact hF₂U d x.1 x.2

/-- **Extension from a region split at a level.** Sections on such a region extend to all points
over the parts. -/
theorem IsPartsSection.exists_extension (hq : leftFibrations q) (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p) {𝒮 : LowerSet (Finset (Fin (n + 1)))}
    (h𝒮 : IsSplitAt k 𝒮) {L : Set (SubOperation π σ)}
    (hL : ∀ y z : SubOperation π σ, (y ⟶ z) → y ∈ L → z ∈ L) {B₀ : B'.Subcomplex}
    (hD : ∀ t, B'.σ 0 t ∈ D) {f : (splitRegion q 𝒮 L B₀ : SSet.{w}) ⟶ E}
    (hf : IsPartsSection q ρ p D f) :
    ∃ F : C ⟶ E, F ≫ p = partsBase q ρ ∧
      (∀ e ∈ levelMarking q D, IsCoCartesianEdge p (F.app _ e)) ∧
      (splitRegion q 𝒮 L B₀).ι ≫ F = f := by
  choose Hb hHb using fun b : Fin (π.obj (σ.obj k)).card =>
    exists_lift_move q hq (isMove_throughMap (b := b))
  obtain ⟨Fl, hFl, hFlf⟩ := hf.exists_lowExtension Hb hHb hp hpart h𝒮.toIsSplitBelow hL hD
  obtain ⟨f₂, hf₂f, hf₂l⟩ := exists_desc_sup (splitRegion q 𝒮 L B₀)
    (pointsOverParts q (lowParts k)) f Fl fun d x h h' => (hFlf d x h' h).symm
  have hf₂ : IsPartsSection q ρ p D f₂ := by
    refine ⟨?_, fun e he => ?_⟩
    · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ ?_)
      rintro ⟨x, hx | hx⟩
      · exact (congrArg (p.app d) (hf₂f d x hx)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hf.comp d) ⟨x, hx⟩)
      · exact (congrArg (p.app d) (hf₂l d x hx)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hFl.comp d) ⟨x, hx⟩)
    · obtain ⟨x, hx | hx⟩ := e
      · exact (congrArg (IsCoCartesianEdge p) (hf₂f _ x hx)).mpr (hf.edge ⟨x, hx⟩ he)
      · exact (congrArg (IsCoCartesianEdge p) (hf₂l _ x hx)).mpr (hFl.edge ⟨x, hx⟩ he)
  obtain ⟨H, hH⟩ := exists_lift_move q hq (isMove_raiseMap (k := k))
  obtain ⟨F, hFp, hFe, hFf⟩ := hf₂.exists_extension_of_raise hp.1 hD le_sup_right hH
    (fun d x hx => hx.imp (fun h => hH.mem_splitRegion x h𝒮.insert_mem raiseMap_levels hL h)
      fun h => hH.mem_pointsOverParts x (fun y (hy : y.1.level ≤ k) => max_le hy le_rfl) h)
    fun d x hx => by
      refine Or.inl (Or.inl (Or.inl (𝒮.lower (fun l hl => Finset.mem_Ici.2 ?_) h𝒮.ici)))
      obtain ⟨i, hi⟩ := mem_levels.1 hl
      have ho : (q.app d (H.app d x)).1.obj i = _ := hH.obj_app x i
      rw [hx i, moveObj_one] at ho
      change l = ((q.app d (H.app d x)).1.obj i).first ∨ l = ((q.app d (H.app d x)).1.obj i).level ∨
        l = ((q.app d (H.app d x)).1.obj i).last at hi
      rw [ho] at hi
      rcases hi with rfl | rfl | rfl
      exacts [le_max_right _ _, le_max_right _ _, x.1.2 i]
  refine ⟨F, hFp, hFe, ?_⟩
  ext d x
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hFf d) ⟨x.1, Or.inl x.2⟩).trans
    (hf₂f d x.1 x.2)

end LanglandsSpectral
