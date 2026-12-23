/-
Lifting against the boundary of a prism.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Attach
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# The boundary of a prism

The product `Δ[m] ⊗ Δ[1]` is filled from its boundary by the `m + 1` simplices with vertices
`(0, 0), …, (i, 0), (i, 1), …, (m, 1)`, each of which meets what is there before it in a horn,
save the last one, which meets it in its boundary.

* `FusionFieldTheory.hasLiftingProperty_prism`: a Kan fibration that lifts against the boundary
  inclusion of dimension `m + 1` lifts against that of the prism over `Δ[m]`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace FusionFieldTheory

variable {m : ℕ}

/-- The monotone map that gives the first coordinates of the vertices of the `i`-th simplex of
the prism. -/
def prismFst (i : Fin (m + 1)) : ⦋m + 1⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.σ i

/-- The monotone map that gives the second coordinates of the vertices of the `i`-th simplex of
the prism. -/
def prismSnd (i : Fin (m + 1)) : ⦋m + 1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun j => if j.1 ≤ i.1 then 0 else 1, fun a b (hab : a.1 ≤ b.1) => by
      dsimp only
      split_ifs <;> first | exact le_rfl | exact Fin.zero_le _ | omega⟩

/-- The `i`-th simplex of the prism, as a map. -/
noncomputable def prismSimplex (i : Fin (m + 1)) :
    (Δ[m + 1] : SSet.{u}) ⟶ Δ[m] ⊗ Δ[1] :=
  lift (SSet.stdSimplex.map (prismFst i)) (SSet.stdSimplex.map (prismSnd i))

/-- The first coordinate of a vertex of the `i`-th simplex of the prism. -/
theorem prismFst_val (i : Fin (m + 1)) (j : Fin (m + 2)) :
    ((prismFst i).toOrderHom j).1 = if j.1 ≤ i.1 then j.1 else j.1 - 1 := by
  change (i.predAbove j).1 = _
  split_ifs with h
  · rw [Fin.predAbove_of_le_castSucc _ _ h]
    rfl
  · rw [Fin.predAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def, Fin.val_castSucc]; omega)]
    rfl

/-- The second coordinate of a vertex of the `i`-th simplex of the prism. -/
theorem prismSnd_val (i : Fin (m + 1)) (j : Fin (m + 2)) :
    ((prismSnd i).toOrderHom j).1 = if j.1 ≤ i.1 then 0 else 1 := by
  change (if j.1 ≤ i.1 then (0 : Fin 2) else 1).1 = _
  split_ifs <;> rfl

/-- A vertex of the `i`-th simplex of the prism is determined by the sum of its coordinates. -/
theorem prism_add_val (i : Fin (m + 1)) (j : Fin (m + 2)) :
    ((prismFst i).toOrderHom j).1 + ((prismSnd i).toOrderHom j).1 = j.1 := by
  rw [prismFst_val, prismSnd_val]
  split_ifs <;> omega

/-- The coordinates of a simplex of the `i`-th simplex of the prism. -/
theorem prismSimplex_app_apply (i : Fin (m + 1)) {n : SimplexCategoryᵒᵖ}
    (s : (Δ[m + 1] : SSet.{u}).obj n) (a : Fin (n.unop.len + 1)) :
    SSet.stdSimplex.asOrderHom ((prismSimplex i).app n s).1 a =
        (prismFst i).toOrderHom (SSet.stdSimplex.asOrderHom s a) ∧
      SSet.stdSimplex.asOrderHom ((prismSimplex i).app n s).2 a =
        (prismSnd i).toOrderHom (SSet.stdSimplex.asOrderHom s a) :=
  ⟨rfl, rfl⟩

instance (i : Fin (m + 1)) : Mono (prismSimplex.{u} i) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro s t h
  apply SSet.stdSimplex.objEquiv.injective
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => Fin.ext ?_))
  have e := prism_add_val i (SSet.stdSimplex.asOrderHom s a)
  rw [← (prismSimplex_app_apply i s a).1, ← (prismSimplex_app_apply i s a).2, h,
    (prismSimplex_app_apply i t a).1, (prismSimplex_app_apply i t a).2, prism_add_val] at e
  exact e.symm

/-- What is filled before the `j`-th simplex: the boundary of the prism and the earlier
simplices. -/
noncomputable def prismStage (j : ℕ) : ((Δ[m] : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
  SSet.Subcomplex.unionProd ∂Δ[m] ∂Δ[1] ⊔
    ⨆ (i : Fin (m + 1)) (_ : i.1 < j), SSet.Subcomplex.range (prismSimplex i)

/-- The next stage adds one simplex. -/
theorem prismStage_succ (i : Fin (m + 1)) :
    prismStage.{u} (m := m) (i.1 + 1) =
      prismStage i.1 ⊔ SSet.Subcomplex.range (prismSimplex i) := by
  refine le_antisymm ?_ ?_
  · refine sup_le (le_sup_left.trans le_sup_left) (iSup₂_le fun k hk => ?_)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
    · exact le_trans (le_trans (le_iSup₂_of_le k hk le_rfl) le_sup_right) le_sup_left
    · obtain rfl : k = i := Fin.ext hk
      exact le_sup_right
  · refine sup_le (sup_le_sup le_rfl (iSup₂_le fun k hk => ?_)) ?_
    · exact le_iSup₂_of_le k (by omega) le_rfl
    · exact le_trans (le_iSup₂_of_le i (by omega) le_rfl) le_sup_right

/-- Membership in a stage of the filling of the prism. -/
theorem mem_prismStage_iff {j : ℕ} {n : SimplexCategoryᵒᵖ}
    (x : ((Δ[m] : SSet.{u}) ⊗ Δ[1]).obj n) :
    x ∈ (prismStage j).obj n ↔
      (¬ Function.Surjective (SSet.stdSimplex.asOrderHom x.2) ∨
          ¬ Function.Surjective (SSet.stdSimplex.asOrderHom x.1)) ∨
        ∃ (i : Fin (m + 1)) (_ : i.1 < j), ∃ s, (prismSimplex i).app n s = x := by
  simp only [prismStage, Subfunctor.max_obj, Subfunctor.iSup_obj, Set.mem_union, Set.mem_iUnion]
  exact or_congr (SSet.Subcomplex.mem_unionProd_iff _ _ x) Iff.rfl

/-- The coordinates of the simplices over the prism, for the membership criteria. -/
theorem prismStage_preimage (i : Fin (m + 1)) {n : SimplexCategoryᵒᵖ}
    (s : (Δ[m + 1] : SSet.{u}).obj n) :
    (prismSimplex i).app n s ∈ (prismStage i.1).obj n ↔
      ∃ v : Fin (m + 2), v ∉ Set.range (SSet.stdSimplex.asOrderHom s) ∧
        (v.1 ≠ i.1 + 1 ∨ i.1 = m) := by
  rw [mem_prismStage_iff]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hit : ∀ v : Fin (m + 2), v.1 ≠ i.1 + 1 ∨ i.1 = m →
        ∃ a, SSet.stdSimplex.asOrderHom s a = v := by
      intro v hv
      by_contra hn
      have := hne v (fun ⟨a, ha⟩ => hn ⟨a, ha⟩)
      rcases hv with hv | hv
      · exact hv this.1
      · exact this.2 hv
    obtain ⟨ai, hai⟩ := hit i.castSucc (Or.inl (by rw [Fin.val_castSucc]; omega))
    rcases h with (h2 | h1) | ⟨k, hk, t, ht⟩
    · apply h2
      intro b
      obtain ⟨c, hc⟩ : ∃ c : Fin (m + 2), (i.1 < m → c.1 = i.1 + 2 ∨ c.1 = i.1 + 1 ∧
          i.1 + 2 > m + 1) ∧ (i.1 = m → c.1 = m + 1) ∧ (c.1 ≠ i.1 + 1 ∨ i.1 = m) := by
        by_cases him : i.1 = m
        · exact ⟨Fin.last _, fun h => absurd him (by omega), fun _ => rfl, Or.inr him⟩
        · exact ⟨⟨i.1 + 2, by omega⟩, fun _ => Or.inl rfl, fun h => absurd h him,
            Or.inl (show i.1 + 2 ≠ i.1 + 1 by omega)⟩
      obtain ⟨ac, hac⟩ := hit c hc.2.2
      rcases Fin.exists_fin_two.1 ⟨b, rfl⟩ with rfl | rfl
      · refine ⟨ai, Fin.ext ?_⟩
        rw [(prismSimplex_app_apply i s ai).2, hai, prismSnd_val]
        simp
      · refine ⟨ac, Fin.ext ?_⟩
        rw [(prismSimplex_app_apply i s ac).2, hac, prismSnd_val, if_neg]
        · rfl
        · rcases hc with ⟨h', h'', -⟩
          have hi := i.2
          by_cases him : i.1 = m
          · rw [h'' him]; omega
          · rcases h' (by omega) with h3 | h3 <;> omega
    · apply h1
      intro b
      obtain ⟨v, hv, hvb⟩ : ∃ v : Fin (m + 2), (v.1 ≠ i.1 + 1 ∨ i.1 = m) ∧
          ((prismFst i).toOrderHom v).1 = b.1 := by
        by_cases hb : b.1 ≤ i.1
        · refine ⟨b.castSucc, Or.inl (by rw [Fin.val_castSucc]; omega), ?_⟩
          rw [prismFst_val, Fin.val_castSucc, if_pos hb]
        · refine ⟨b.succ, Or.inl (by rw [Fin.val_succ]; omega), ?_⟩
          rw [prismFst_val, Fin.val_succ, if_neg (by omega)]
          omega
      obtain ⟨a, ha⟩ := hit v hv
      refine ⟨a, Fin.ext ?_⟩
      rw [(prismSimplex_app_apply i s a).1, ha, hvb]
    · have e1 := (prismSimplex_app_apply k t ai).1
      have e2 := (prismSimplex_app_apply k t ai).2
      rw [ht, (prismSimplex_app_apply i s ai).1, hai] at e1
      rw [ht, (prismSimplex_app_apply i s ai).2, hai] at e2
      have e1' := congrArg Fin.val e1
      have e2' := congrArg Fin.val e2
      rw [prismFst_val, prismFst_val, Fin.val_castSucc, if_pos le_rfl] at e1'
      rw [prismSnd_val, prismSnd_val, Fin.val_castSucc, if_pos le_rfl] at e2'
      split_ifs at e1' e2' with hjk
      omega
  · rintro ⟨v, hv, hv'⟩
    have hv'' : ∀ a, (SSet.stdSimplex.asOrderHom s a).1 ≠ v.1 := fun a ha =>
      hv ⟨a, Fin.ext ha⟩
    by_cases h1 : v.1 = i.1 + 1
    · refine Or.inl (Or.inl fun hs => ?_)
      obtain ⟨a, ha⟩ := hs 1
      have e := congrArg Fin.val ha
      rw [(prismSimplex_app_apply i s a).2, prismSnd_val] at e
      have := (SSet.stdSimplex.asOrderHom s a).2
      have := hv'' a
      split_ifs at e with hle
      · exact absurd e (by decide)
      · omega
    by_cases h0 : v.1 = i.1
    · by_cases hi : i.1 = 0
      · refine Or.inl (Or.inl fun hs => ?_)
        obtain ⟨a, ha⟩ := hs 0
        have e := congrArg Fin.val ha
        rw [(prismSimplex_app_apply i s a).2, prismSnd_val] at e
        have := hv'' a
        split_ifs at e with hle
        · omega
        · exact absurd e (by decide)
      · refine Or.inr ⟨⟨i.1 - 1, by omega⟩, show i.1 - 1 < i.1 by omega, s, ?_⟩
        refine Prod.ext ?_ ?_ <;> apply SSet.stdSimplex.objEquiv.injective <;>
          refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => Fin.ext ?_)) <;>
          have := hv'' a
        · change ((prismFst _).toOrderHom (SSet.stdSimplex.asOrderHom s a)).1 =
            ((prismFst _).toOrderHom (SSet.stdSimplex.asOrderHom s a)).1
          rw [prismFst_val, prismFst_val]
          dsimp only
          split_ifs <;> omega
        · change ((prismSnd _).toOrderHom (SSet.stdSimplex.asOrderHom s a)).1 =
            ((prismSnd _).toOrderHom (SSet.stdSimplex.asOrderHom s a)).1
          rw [prismSnd_val, prismSnd_val]
          dsimp only
          split_ifs <;> omega
    · refine Or.inl (Or.inr fun hs => ?_)
      obtain ⟨a, ha⟩ := hs ⟨((prismFst i).toOrderHom v).1, ((prismFst i).toOrderHom v).2⟩
      have e := congrArg Fin.val ha
      rw [(prismSimplex_app_apply i s a).1] at e
      dsimp only at e
      rw [prismFst_val, prismFst_val] at e
      have := hv'' a
      split_ifs at e <;> omega

/-- The last stage is the whole prism. -/
theorem prismStage_top : prismStage.{u} (m := m) (m + 1) = ⊤ := by
  refine top_le_iff.1 fun n x _ => (mem_prismStage_iff x).2 (Or.inr ?_)
  set a := SSet.stdSimplex.asOrderHom x.1
  set b := SSet.stdSimplex.asOrderHom x.2
  have hb : ∀ c, (b c).1 = 0 ∨ (b c).1 = 1 := fun c => by have := (b c).2; omega
  have hmono : ∀ c d, c ≤ d → (a c).1 ≤ (a d).1 ∧ (b c).1 ≤ (b d).1 :=
    fun c d h => ⟨a.monotone h, b.monotone h⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin (m + 1), ∀ c, ((b c).1 = 0 → (a c).1 ≤ i.1) ∧
      ((b c).1 = 1 → i.1 ≤ (a c).1) := by
    let F := (Finset.univ : Finset (Fin (n.unop.len + 1))).filter fun c => (b c).1 = 0
    by_cases hF : F.Nonempty
    · obtain ⟨c₀, hc₀, hmax⟩ := F.exists_max_image (fun c => (a c).1) hF
      refine ⟨a c₀, fun c => ⟨fun h => hmax c (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩),
        fun h => ?_⟩⟩
      rcases le_total c₀ c with hle | hle
      · exact (hmono _ _ hle).1
      · have := (hmono _ _ hle).2
        have := (Finset.mem_filter.1 hc₀).2
        omega
    · exact ⟨0, fun c => ⟨fun h => absurd ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩ hF,
        fun _ => Nat.zero_le _⟩⟩
  let t : Fin (n.unop.len + 1) →o Fin (m + 2) :=
    ⟨fun c => ⟨(a c).1 + (b c).1, by have := (a c).2; have := hb c; omega⟩,
      fun c d h => add_le_add (hmono c d h).1 (hmono c d h).2⟩
  refine ⟨i, i.2, SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk t), ?_⟩
  refine Prod.ext ?_ ?_ <;> apply SSet.stdSimplex.objEquiv.injective <;>
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => Fin.ext ?_))
  · change ((prismFst i).toOrderHom (t c)).1 = (a c).1
    rw [prismFst_val]
    change (if (a c).1 + (b c).1 ≤ i.1 then (a c).1 + (b c).1 else (a c).1 + (b c).1 - 1) = _
    have := hi c
    rcases hb c with h | h <;> split_ifs <;> omega
  · change ((prismSnd i).toOrderHom (t c)).1 = (b c).1
    rw [prismSnd_val]
    change (if (a c).1 + (b c).1 ≤ i.1 then 0 else 1) = _
    have := hi c
    rcases hb c with h | h <;> split_ifs <;> omega

variable {E B : SSet.{u}}

/-- A Kan fibration that lifts against the boundary inclusion of dimension `m + 1` lifts against
the inclusion of the boundary of the prism over `Δ[m]`. -/
theorem hasLiftingProperty_prism (p : E ⟶ B) [Fibration p]
    (h : HasLiftingProperty (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι p) :
    HasLiftingProperty
      (SSet.Subcomplex.unionProd (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex) ∂Δ[1]).ι p := by
  suffices key : ∀ (d j : ℕ), j + d = m + 1 →
      HasLiftingProperty (prismStage.{u} (m := m) j).ι p by
    have h0 := key (m + 1) 0 (by omega)
    have e : prismStage.{u} (m := m) 0 =
        SSet.Subcomplex.unionProd (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex) ∂Δ[1] := by
      simp [prismStage]
    rwa [e] at h0
  intro d
  induction d with
  | zero =>
    intro j hj
    obtain rfl : j = m + 1 := by omega
    rw [prismStage_top]
    have : IsIso (⊤ : ((Δ[m] : SSet.{u}) ⊗ Δ[1]).Subcomplex).ι :=
      inferInstanceAs (IsIso (SSet.Subcomplex.topIso _).hom)
    infer_instance
  | succ d ih =>
    intro j hj
    let i : Fin (m + 1) := ⟨j, by omega⟩
    have hle : prismStage.{u} (m := m) j ≤ prismStage (j + 1) :=
      (prismStage_succ i).symm ▸ le_sup_left
    have hA : HasLiftingProperty (SSet.Subcomplex.homOfLE hle) p := by
      by_cases hjm : j = m
      · refine hasLiftingProperty_homOfLE_attach (prismSimplex i) (prismStage_succ i) ?_ p h hle
        ext n s
        refine (prismStage_preimage i s).trans ?_
        change _ ↔ ¬ Function.Surjective (SSet.stdSimplex.asOrderHom s)
        simp only [Function.Surjective, not_forall, Set.mem_range]
        exact ⟨fun ⟨v, hv, _⟩ => ⟨v, hv⟩, fun ⟨v, hv⟩ => ⟨v, hv, Or.inr hjm⟩⟩
      · let w : Fin (m + 2) := ⟨j + 1, by omega⟩
        refine hasLiftingProperty_homOfLE_attach (A := Λ[m + 1, w]) (prismSimplex i)
          (prismStage_succ i) ?_ p
          ((SSet.anodyneExtensions.horn_ι w) p
            ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)) hle
        ext n s
        refine (prismStage_preimage i s).trans ?_
        rw [SSet.mem_horn_iff, ne_eq, Set.eq_univ_iff_forall, not_forall]
        refine exists_congr fun v => ?_
        simp only [Set.mem_union, Set.mem_singleton_iff, not_or]
        refine and_congr_right fun _ => ⟨fun hv hvw => ?_, fun hv => Or.inl fun hv' => ?_⟩
        · subst hvw
          rcases hv with hv | hv
          · exact hv rfl
          · exact hjm hv
        · exact hv (Fin.ext hv')
    have := ih (j + 1) (by omega)
    rw [← SSet.Subcomplex.homOfLE_ι hle]
    infer_instance

end FusionFieldTheory
