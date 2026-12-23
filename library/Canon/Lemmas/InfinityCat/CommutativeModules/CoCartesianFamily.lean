import Canon.Lemmas.InfinityCat.CommutativeModules.Admissible
import Canon.Lemmas.InfinityCat.CommutativeModules.InitialFamily
import Canon.Lemmas.InfinityCat.KanExtension.InitialCone
import Canon.Lemmas.InfinityCat.SymmetricMonoidalCoCartesianCriterion

/-!
# Families of coCartesian edges on semi-inert maps

In a symmetric monoidal infinity-category a family on a category with an initial object consists of
coCartesian edges as soon as the edges from the initial object to the points of each value are so.
Hence it is enough to look at inert arrows at one position and at null maps on the part from which a
transport extends, and an admissible extension of a family of coCartesian edges is one as well: over
one step such a family is a transport.

## Main results

* `InfinityCat.IsSymmetricMonoidal.isCoCartesianEdge_app_of_isInitial`
* `InfinityCat.SemiInertOver.isCoCartesianEdge_initialPart`
* `InfinityCat.LabelledSemiInert.IsAdmissible.isCoCartesianEdge`
* `InfinityCat.LabelledSemiInert.isTransport_of_isCoCartesianEdge`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- A family on a category with an initial object carries all edges to coCartesian ones if the
edges from the initial object to the points of each value are so. -/
theorem IsSymmetricMonoidal.isCoCartesianEdge_app_of_isInitial (hq : IsSymmetricMonoidal q)
    {K : Type u} [Category.{0} K] {o : K} (ho : IsInitial o) (F : nerve K ⟶ C)
    (h : ∀ b : K, ∃ n, q.app (op ⦋0⦌) (F.app (op ⦋0⦌) (nerveEquiv.symm b)) = NFin.pt n ∧
      ∀ i : Fin n, ∃ (c : K) (f : b ⟶ c), IsCoCartesianEdge q (F.app _ (nerve.edgeMk f).edge) ∧
        q.app _ (F.app _ (nerve.edgeMk f).edge) = (NFin.rho n i).edge ∧
        IsCoCartesianEdge q (F.app _ (nerve.edgeMk (ho.to c)).edge)) (e) :
    IsCoCartesianEdge q (F.app (op ⦋1⦌) e) := by
  have hi : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have key : ∀ b : K, IsCoCartesianEdge q (F.app _ (nerve.edgeMk (ho.to b)).edge) := fun b => by
    obtain ⟨n, hn, hb⟩ := h b
    refine hq.isCoCartesianEdge_of_rho ((nerve.edgeMk (ho.to b)).map F) hn fun i => ?_
    obtain ⟨c, f, hf, hfq, hc⟩ := hb i
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff (ho.to b) f _).2 (ho.hom_ext _ (ho.to c))
    exact ⟨_, (nerve.edgeMk f).map F, (nerve.edgeMk (ho.to c)).map F, hf, hfq, ⟨t.map F⟩, hc⟩
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  let t : (nerve K) _⦋2⦌ := ComposableArrows.mk₂ (ho.to a) f
  have ht : ∀ (i : Fin 3) {x : (nerve K) _⦋1⦌}, (nerve K).δ i t = x →
      C.δ i (F.app _ t) = F.app _ x := fun i _ hx =>
    (δ_naturality_apply F i t).symm.trans (congrArg (F.app _) hx)
  rw [← ht 0 (nerve.δ₀_mk₂_eq _ _)]
  refine IsCoCartesianEdge.second_of_triangle hi (F.app _ t) ?_ ?_
  · rw [ht 2 (nerve.δ₂_mk₂_eq _ _)]
    exact key a
  · rw [ht 1 (nerve.δ₁_mk₂_eq _ _), ho.hom_ext (ho.to a ≫ f) (ho.to b)]
    exact key b

namespace SemiInertOver

variable {n : ℕ} (σ : ComposableArrows FinPtd.{u} n)

/-- The identity at the start. -/
abbrev start : SemiInertOver σ :=
  ⟨{ left := 0, right := σ.obj 0, hom := 𝟙 _ }, FinPtd.isSemiInert_id _⟩

/-- The identity at the start is the first semi-inert map. -/
def isInitialStart : IsInitial (start σ) :=
  IsInitial.ofUniqueHom (fun a => ObjectProperty.homMk
    { left := homOfLE (Fin.zero_le _)
      right := σ.map (homOfLE (Fin.zero_le _)) ≫ a.obj.hom
      w := (Category.id_comp _).symm }) fun _ f => ObjectProperty.hom_ext _
    (CommaMorphism.ext (Subsingleton.elim _ _) ((Category.id_comp _).symm.trans f.hom.w.symm))


/-- A family on the initial part which carries inert arrows at one position and the arrows between
null maps to coCartesian edges carries all arrows to such edges. -/
theorem isCoCartesianEdge_initialPart [hq : IsSymmetricMonoidal q]
    {H : nerve (InitialPart σ) ⟶ C} (hH : H ≫ q = nerveMap (ObjectProperty.ι _) ≫ target σ)
    (hi : ∀ (a b : InitialPart σ) (g : a ⟶ b), lev a.obj = lev b.obj →
      FinPtd.IsInert g.hom.hom.right → IsCoCartesianEdge q (H.app _ (nerve.edgeMk g).edge))
    (hn : ∀ (a b : InitialPart σ) (g : a ⟶ b), IsNull a.obj → IsNull b.obj →
      IsCoCartesianEdge q (H.app _ (nerve.edgeMk g).edge)) (e) :
    IsCoCartesianEdge q (H.app (op ⦋1⦌) e) := by
  have hs := isInitialStart σ
  let o : InitialPart σ := ⟨start σ, Or.inl rfl⟩
  have ho : IsInitial o := IsInitial.ofUniqueHom (fun a => ObjectProperty.homMk (hs.to a.obj))
    fun a g => ObjectProperty.hom_ext _ (hs.hom_ext _ _)
  have hHq : ∀ {m} (x : (nerve (InitialPart σ)).obj m),
      q.app _ (H.app _ x) = (target σ).app _ ((nerveMap (ObjectProperty.ι _)).app _ x) :=
    fun x => ConcreteCategory.congr_hom (NatTrans.congr_app hH _) x
  have hnone : ∀ {k : ℕ} {x : Option (Fin k)} {m : ℕ} {g : Fin k → Option (Fin m)},
      (∀ i, g i = none) → x.bind g = none := fun {_ x _ _} hg => by
    cases x
    exacts [rfl, hg _]
  refine hq.isCoCartesianEdge_app_of_isInitial ho H (fun b => ⟨b.obj.obj.right.card,
    (hHq _).trans (ComposableArrows.ext₀ rfl), fun j => ?_⟩) e
  obtain ⟨⟨⟨l, T, α⟩, hα⟩, hb⟩ := b
  let β : σ.obj l ⟶ FinPtd.of 1 := α ≫ FinPtd.rho _ j
  have hβ : FinPtd.IsSemiInert β := FinPtd.semiInert.comp_mem _ _ hα
    (FinPtd.inertMaps_le_semiInert _ (FinPtd.inertMaps_rho _ j))
  have hc : l = 0 ∨ FinPtd.IsNull β := hb.imp id fun h i => congrArg (Option.bind · _) (h i)
  let c : InitialPart σ := ⟨⟨{ left := l, right := FinPtd.of 1, hom := β }, hβ⟩, hc⟩
  refine ⟨c, ObjectProperty.homMk (ObjectProperty.homMk
    { left := 𝟙 _, right := FinPtd.rho _ j, w := congrArg (· ≫ β) (σ.map_id l) }),
    hi _ _ _ rfl (FinPtd.inertMaps_rho _ j), (hHq _).trans (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm), ?_⟩
  by_cases hN : FinPtd.IsNull β
  · let z : InitialPart σ := ⟨⟨{ left := 0, right := FinPtd.of 0, hom := fun _ => none },
      FinPtd.IsNull.isSemiInert fun _ => rfl⟩, Or.inl rfl⟩
    let g : z ⟶ c := ObjectProperty.homMk (ObjectProperty.homMk
      { left := homOfLE (Fin.zero_le _), right := fun i => i.elim0, w := funext fun _ => hnone hN })
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff (ho.to z) g _).2 (ho.hom_ext _ (ho.to c))
    have := IsCoCartesianEdge.long_of_triangle hq.isCoCartesianFibration.1 (t.map H).simplex
      ((t.map H).d₂.symm ▸ hi _ _ (ho.to z) rfl fun y => y.elim0)
      ((t.map H).d₀.symm ▸ hn _ _ g (fun _ => rfl) hN)
    rwa [(t.map H).d₁] at this
  · obtain rfl := hc.resolve_right hN
    have e : (ho.to c).hom.hom.right = β := (Category.id_comp _).symm.trans
      ((ho.to c).hom.hom.w.symm.trans ((congrArg (σ.map · ≫ β) (Subsingleton.elim _ (𝟙 _))).trans
        (congrArg (· ≫ β) (σ.map_id _))))
    obtain ⟨i, hi'⟩ := not_forall.1 hN
    have hy : ∀ y : Fin 1, β i = some y := fun y => by
      obtain ⟨y', h⟩ := Option.ne_none_iff_exists'.1 hi'
      exact h.trans (congrArg some (Subsingleton.elim _ _))
    exact hi _ _ _ rfl (e ▸ fun y =>
      ⟨i, hy y, fun i' h => (hβ i i' ((hy y).trans h.symm) hi').symm⟩)

end SemiInertOver

namespace LabelledSemiInert

variable {n : ℕ} {σ : ComposableArrows FinPtd.{u} n}

/-- Every point of a labelled map is kept by an inert arrow to a pure map. -/
theorem exists_rho (b : LabelledSemiInert σ) (j : Fin b.base.obj.right.card) :
    ∃ (l : Fin (n + 1)) (β : σ.obj l ⟶ FinPtd.of 1) (hβ : FinPtd.IsSemiInert β)
      (f : b ⟶ (ofSemiInert σ).obj ⟨{ left := l, right := FinPtd.of 1, hom := β }, hβ⟩),
      IsInertHom f ∧ f.toHom.hom.right = FinPtd.rho.{u} b.base.obj.right.card j := by
  have hrho : ∀ {z z'}, FinPtd.rho.{u} b.base.obj.right.card j z = some z' → z = j := by
    intro z z' h
    by_contra hz
    exact nomatch (if_neg hz).symm.trans h
  by_cases hj : ∃ i, b.base.obj.hom i = some j
  · obtain ⟨i, hi⟩ := hj
    have hl : b.label j = b.base.obj.left := b.label_eq_of_mem_image i j hi
    refine ⟨b.base.obj.left, b.base.obj.hom ≫ FinPtd.rho _ j, FinPtd.semiInert.comp_mem _ _
      b.base.property (FinPtd.inertMaps_le_semiInert _ (FinPtd.inertMaps_rho _ j)),
      ⟨ObjectProperty.homMk { left := 𝟙 _, right := FinPtd.rho _ j, w := ?_ }, fun z z' h => ?_⟩,
      ⟨FinPtd.inertMaps_rho _ j, fun z z' h => ?_, Or.inl rfl⟩, rfl⟩
    · exact congrArg (· ≫ b.base.obj.hom ≫ FinPtd.rho _ j) (σ.map_id _)
    · rw [hrho h, hl]
      exact le_rfl
    · rw [hrho h, hl]
      rfl
  · have hnull : FinPtd.IsNull (fun _ => none : σ.obj (b.label j) ⟶ FinPtd.of 1) := fun _ => rfl
    refine ⟨b.label j, fun _ => none, hnull.isSemiInert, ⟨ObjectProperty.homMk
      { left := homOfLE (b.lev_le_label j), right := FinPtd.rho _ j, w := funext fun i => ?_ },
        fun z z' h => ?_⟩, ⟨FinPtd.inertMaps_rho _ j, fun z z' h => ?_, Or.inr hnull⟩, rfl⟩
    · have h₁ : (b.base.obj.hom i).bind (FinPtd.rho _ j) = none := by
        by_contra hx
        obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hx
        obtain ⟨z, hz, hz'⟩ := Option.bind_eq_some_iff.1 ht
        exact hj ⟨i, hz.trans (congrArg some (hrho hz'))⟩
      refine Eq.trans ?_ h₁.symm
      exact (show ∀ o : Option _, o.bind (fun _ => none) = none by rintro (_ | _) <;> rfl) _
    · rw [hrho h]
      exact le_rfl
    · rw [hrho h]
      rfl

/-- The identity at the start is the first labelled map. -/
def isInitialStart : IsInitial ((ofSemiInert σ).obj (SemiInertOver.start σ)) :=
  IsInitial.ofUniqueHom (fun a => ⟨(SemiInertOver.isInitialStart σ).to a.base,
    fun _ _ _ => Fin.zero_le _⟩) fun _ _ => hom_ext ((SemiInertOver.isInitialStart σ).hom_ext _ _)

variable [hq : IsSymmetricMonoidal q]

/-- An admissible map that extends a family of coCartesian edges carries all edges to coCartesian
ones. -/
theorem IsAdmissible.isCoCartesianEdge {F : nerve (LabelledSemiInert σ) ⟶ C} (hF : IsAdmissible q F)
    (h : ∀ e, IsCoCartesianEdge q ((nerveMap (ofSemiInert σ) ≫ F).app (op ⦋1⦌) e)) (e) :
    IsCoCartesianEdge q (F.app (op ⦋1⦌) e) := by
  have hFq : ∀ {m} (x : (nerve (LabelledSemiInert σ)).obj m),
      q.app _ (F.app _ x) = (target σ).app _ x :=
    fun x => ConcreteCategory.congr_hom (NatTrans.congr_app hF.1 _) x
  refine hq.isCoCartesianEdge_app_of_isInitial isInitialStart F (fun b =>
    ⟨b.base.obj.right.card, (hFq _).trans (ComposableArrows.ext₀ rfl), fun j => ?_⟩) e
  obtain ⟨l, β, hβ, f, hf, hfr⟩ := exists_rho b j
  refine ⟨_, f, hF.2 _ _ f hf, (hFq _).trans (ComposableArrows.ext₁ rfl rfl
    (hfr.trans ((Category.id_comp _).trans (Category.comp_id _)).symm)), ?_⟩
  refine (congrArg (IsCoCartesianEdge q) (congrArg (F.app _) ?_)).mp
    (h (ComposableArrows.mk₁ ((SemiInertOver.isInitialStart σ).to
      ⟨{ left := l, right := FinPtd.of 1, hom := β }, hβ⟩)))
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A family of coCartesian edges over one step is a transport. -/
theorem isTransport_of_isCoCartesianEdge {σ : ComposableArrows FinPtd.{u} 1}
    {G : nerve (SemiInertOver σ) ⟶ C} (h : ∀ e, IsCoCartesianEdge q (G.app (op ⦋1⦌) e)) :
    IsTransport q G := by
  rintro F hF rfl b -
  have : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let s : ObjectProperty.FullSubcategory (IsInitialPart (σ := σ)) :=
    ⟨(ofSemiInert σ).obj (SemiInertOver.start σ), Or.inl rfl⟩
  have hs : IsInitial s.obj := isInitialStart
  have hv : IsInitial (CostructuredArrow.mk (S := ObjectProperty.ι _) (Y := s) (hs.to b)) :=
    IsInitial.ofUniqueHom (fun a => CostructuredArrow.homMk
      (ObjectProperty.homMk (hs.to a.left.obj)) (hs.hom_ext _ _)) fun a f =>
        CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (hs.hom_ext _ _))
  exact NerveCone.isColimitOver_of_isInitial hv fun e => hF.isCoCartesianEdge h _

end LabelledSemiInert

end InfinityCat
