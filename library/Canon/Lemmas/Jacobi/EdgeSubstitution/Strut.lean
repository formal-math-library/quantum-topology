/-
Struts put back into the cuts of a diagram.
-/
import Canon.Lemmas.Jacobi.EdgeSubstitution.Degree
import Canon.Lemmas.Jacobi.EdgeSubstitution.Reach
import Canon.Lemmas.Jacobi.ChordSubstitutionStrut

/-!
# Struts put back into the cuts of a diagram

A strut at each cut of a diagram closes the cut again, in two ways.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Diagram

namespace Diagram

variable {V L M W P : Type*} [DecidableEq V] [DecidableEq L] [DecidableEq M] [DecidableEq W]
  [DecidableEq P] [Fintype L] [Fintype M] [Fintype P] [IsEmpty W]
  {φ : P ↪ L ⊕ M} (hφ : ∀ y, (∃ p, φ p = y) ↔ ∃ m, y = Sum.inr m)

/-- The legs that are left when all legs of the second kind are glued. -/
def leftLegs : L ≃ {x : P ⊕ (L ⊕ M) // matching φ x = x} :=
  Equiv.ofBijective (fun l => ⟨Sum.inr (Sum.inl l), matching_inr_of_not_exists φ fun h => by
      obtain ⟨m, hm⟩ := (hφ _).mp h
      exact Sum.inl_ne_inr hm⟩)
    ⟨fun l l' h => Sum.inl_injective (Sum.inr_injective (congrArg Subtype.val h)), fun x => by
      obtain ⟨y, hy, hy'⟩ := (matching_eq_self_iff φ x.1).mp x.2
      rcases y with l | m
      · exact ⟨l, Subtype.ext hy.symm⟩
      · exact absurd ((hφ _).mpr ⟨m, rfl⟩) hy'⟩

/-- A graph in which the glued edges lead from each old half-edge to its partner. -/
theorem glue_eq_map [Finite V] {G : Diagram (W ⊕ V) (P ⊕ (L ⊕ M))} {Γ : Diagram V L}
    (h : G.GlueValid (matching φ))
    (hr : ∀ x : HalfEdge V L, G.Reach (matching φ)
      (Sum.map (Prod.map Sum.inr id) (fun l => Sum.inr (Sum.inl l)) x)
      (Sum.map (Prod.map Sum.inr id) (fun l => Sum.inr (Sum.inl l)) (Γ.pair x))) :
    G.glue (matching φ) h = Γ.map (halfEdgeEquiv (Equiv.emptySum W V).symm (leftLegs hφ)) := by
  have hj : ∀ x : HalfEdge V L,
      glueIncl (matching φ) (halfEdgeEquiv (Equiv.emptySum W V).symm (leftLegs hφ) x) =
        Sum.map (Prod.map Sum.inr id) (fun l => Sum.inr (Sum.inl l)) x := by
    rintro (x | x) <;> rfl
  refine Diagram.ext fun z => ?_
  obtain ⟨x, rfl⟩ := (halfEdgeEquiv (Equiv.emptySum W V).symm (leftLegs hφ)).surjective z
  refine glueIncl_injective (matching φ) ?_
  rw [glueIncl_glue_pair, map_pair_apply, hj, hj]
  refine G.glueEnd_eq_of_reach (matching_matching φ) ?_ ?_ ?_ (hr x)
  · rw [← hj]; exact legMap_glueIncl _ _
  · rw [← hj]; exact legMap_glueIncl _ _
  · rw [← hj, ← hj]
    exact fun e => Γ.pair_ne x ((halfEdgeEquiv _ _).injective (glueIncl_injective _ e))

end Diagram

variable {S : Type} {n : ℕ} {D : TangleDiagram S} {c : Fin n → HalfEdge D.V D.L}
  {W : TangleDiagram (Colour n)} {φ : W.L ↪ D.L ⊕ Fin n × Fin 2}
  (hφ : ∀ y, ∀ l ∈ W.legs y, φ l = Sum.inr (y, 0) ∨ φ l = Sum.inr (y, 1))

include hφ

/-- The legs are glued to the ends of the loose edges. -/
theorem exists_eq_iff_of_card (hW : Fintype.card W.L = 2 * n) (y : D.L ⊕ Fin n × Fin 2) :
    (∃ p, φ p = y) ↔ ∃ m, y = Sum.inr m := by
  have h : ∀ p, ∃ m, φ p = Sum.inr m := fun p => by
    obtain ⟨i, hi⟩ := W.legs_cover p
    rcases hφ i p hi with h | h <;> exact ⟨_, h⟩
  choose f hf using h
  have hf' : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨fun p q e => φ.injective ?_, ?_⟩
    · rw [hf, hf, e]
    · rw [hW, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  refine ⟨fun ⟨p, hp⟩ => ⟨f p, by rw [← hp, hf]⟩, fun ⟨m, hm⟩ => ?_⟩
  obtain ⟨p, rfl⟩ := hf'.2 m
  exact ⟨p, by rw [hf, hm]⟩

/-- The strut from one end of a loose edge leads to the other. -/
theorem reach_sum_of_reach [IsEmpty W.V] (hW : Fintype.card W.L = 2 * n)
    (hedge : ∀ a b y, W.graph.pair (Sum.inr a) = Sum.inr b → a ∈ W.legs y → b ∈ W.legs y)
    {F : Diagram D.V (D.L ⊕ Fin n × Fin 2)} {x y : HalfEdge D.V (D.L ⊕ Fin n × Fin 2)}
    (h : F.Reach (turnEdges D.L n) x y) :
    (W.graph.sum F).Reach (matching φ) (sumEquiv W.V D.V W.L _ (Sum.inr x))
      (sumEquiv W.V D.V W.L _ (Sum.inr y)) := by
  induction h with
  | refl => exact Reach.refl _ _ _
  | @tail z w _ hzw ih =>
    refine ih.trans ?_
    rcases hzw with rfl | rfl
    · rw [← sum_pair_inr W.graph F z]
      exact reach_pair _ _ _
    · rcases old_or_new z with ⟨z, rfl⟩ | ⟨i, b, rfl⟩
      · rcases z with z | z <;> exact Reach.refl _ _ _
      · obtain ⟨p, hp⟩ := (exists_eq_iff_of_card hφ hW (Sum.inr (i, b))).mpr ⟨_, rfl⟩
        obtain ⟨q, hq⟩ : ∃ q, W.graph.pair (Sum.inr p) = Sum.inr q := by
          rcases h : W.graph.pair (Sum.inr p) with ⟨v, _⟩ | q
          · exact isEmptyElim v
          · exact ⟨q, rfl⟩
        have hpi : p ∈ W.legs i := by
          obtain ⟨j, hj⟩ := W.legs_cover p
          rcases hφ j p hj with h | h <;> rw [hp] at h <;>
            obtain rfl : i = j := congrArg Prod.fst (Sum.inr_injective h) <;> exact hj
        have hqp : q ≠ p := fun e => W.graph.pair_ne (Sum.inr p) (by rw [hq, e])
        have hq' : φ q = Sum.inr (i, b.rev) := by
          have h1 : φ q ≠ Sum.inr (i, b) := fun e => hqp (φ.injective (e.trans hp.symm))
          rcases hφ i q (hedge p q i hq hpi) with h | h <;> rw [h] at h1 ⊢ <;> fin_cases b <;>
            simp_all
        have e1 : legMap (V := W.V ⊕ D.V) (matching φ) (Sum.inr (Sum.inr (Sum.inr (i, b)))) =
            Sum.inr (Sum.inl p) := by
          rw [← hp]
          exact congrArg Sum.inr (matching_inr_apply φ p)
        have e2 : (W.graph.sum F).pair (Sum.inr (Sum.inl p)) = Sum.inr (Sum.inl q) := by
          have h := sum_pair_inl W.graph F (Sum.inr p)
          rwa [hq] at h
        have e3 : legMap (V := W.V ⊕ D.V) (matching φ) (Sum.inr (Sum.inl q)) =
            Sum.inr (Sum.inr (Sum.inr (i, b.rev))) := congrArg (fun x => Sum.inr (Sum.inr x)) hq'
        have r1 := (W.graph.sum F).reach_legMap (matching φ) (Sum.inr (Sum.inr (Sum.inr (i, b))))
        have r2 := (W.graph.sum F).reach_pair (matching φ) (Sum.inr (Sum.inl p))
        have r3 := (W.graph.sum F).reach_legMap (matching φ) (Sum.inr (Sum.inl q))
        rw [e1] at r1
        rw [e2] at r2
        rw [e3] at r3
        exact (r1.trans r2).trans r3

/-- Struts at all the loose edges give the graph back. -/
theorem glue_struts_eq_map [IsEmpty W.V] (hW : Fintype.card W.L = 2 * n)
    (hedge : ∀ a b y, W.graph.pair (Sum.inr a) = Sum.inr b → a ∈ W.legs y → b ∈ W.legs y)
    {l : List (Fin n)} (hl : l.Nodup)
    (h : (W.graph.sum (D.graph.cut c l)).GlueValid (matching φ)) :
    (W.graph.sum (D.graph.cut c l)).glue (matching φ) h = D.graph.map
      (halfEdgeEquiv (Equiv.emptySum W.V D.V).symm (leftLegs (exists_eq_iff_of_card hφ hW))) := by
  refine glue_eq_map _ h fun x => ?_
  have hj : ∀ x : HalfEdge D.V D.L,
      (Sum.map (Prod.map Sum.inr id) (fun l => Sum.inr (Sum.inl l)) x :
        HalfEdge (W.V ⊕ D.V) (W.L ⊕ (D.L ⊕ Fin n × Fin 2))) =
        sumEquiv W.V D.V W.L _ (Sum.inr (Sum.map id Sum.inl x)) := by
    rintro (x | x) <;> rfl
  rw [hj, hj]
  exact reach_sum_of_reach hφ hW hedge (D.graph.reach_cut_old c hl x)

/-- Struts can be glued at all the loose edges. -/
theorem glueAdmissible_struts [IsEmpty W.V] (hW : Fintype.card W.L = 2 * n)
    (hedge : ∀ a b y, W.graph.pair (Sum.inr a) = Sum.inr b → a ∈ W.legs y → b ∈ W.legs y)
    {l : List (Fin n)} (hl : l.Nodup) (hl' : ∀ i, i ∈ l) :
    W.forgetColours.GlueAdmissible (D.cutDiagram c hl) φ := by
  have hv : (W.graph.sum (D.graph.cut c l)).GlueValid (matching φ) :=
    glueValid_of_involutive _ (matching_matching φ)
  refine ⟨hv, (glueProper_iff_reach _ (matching_matching φ)).mpr ?_, ?_⟩
  · have hold : ∀ x : HalfEdge D.V D.L,
        legMap (V := W.V ⊕ D.V) (matching φ)
            (sumEquiv W.V D.V W.L _ (Sum.inr (Sum.map id Sum.inl x))) =
          sumEquiv W.V D.V W.L _ (Sum.inr (Sum.map id Sum.inl x)) := by
      rintro (x | x)
      · rfl
      · refine congrArg Sum.inr (matching_inr_of_not_exists φ fun h => ?_)
        obtain ⟨m, hm⟩ := (exists_eq_iff_of_card hφ hW _).mp h
        exact Sum.inl_ne_inr hm
    have hnew : ∀ m : Fin n × Fin 2, ∃ y, legMap (V := W.V ⊕ D.V) (matching φ) y = y ∧
        (W.graph.sum (D.graph.cut c l)).Reach (matching φ) (Sum.inr (Sum.inr (Sum.inr m))) y :=
      fun m => by
        obtain ⟨x, hx⟩ := D.graph.reach_cut_new c hl (hl' m.1) m.2
        exact ⟨_, hold x, reach_sum_of_reach hφ hW hedge hx⟩
    rintro (p | d | m)
    · obtain ⟨m, hm⟩ := (exists_eq_iff_of_card hφ hW (φ p)).mp ⟨p, rfl⟩
      obtain ⟨y, hy, hr⟩ := hnew m
      refine ⟨y, hy, Reach.trans ?_ hr⟩
      rw [← hm]
      exact reach_legMap _ _ (Sum.inr (Sum.inl p))
    · exact ⟨_, hold (Sum.inr d), Reach.refl _ _ _⟩
    · exact hnew m
  · rintro (v | v)
    · exact isEmptyElim v
    · obtain ⟨d, hd⟩ := D.linked_leg v
      refine ⟨leftLegs (exists_eq_iff_of_card hφ hW) d, ?_⟩
      have h := Linked.map_sumCongr (Equiv.emptySum W.V D.V).symm
        (leftLegs (exists_eq_iff_of_card hφ hW)) hd
      rw [← glue_struts_eq_map hφ hW hedge hl hv] at h
      exact h

variable (k : Type*) [Field k] (κ : S → SiteKind)

/-- The class of a diagram with struts at all its cuts. -/
theorem skeletonClass_struts [IsEmpty W.V] (hW : Fintype.card W.L = 2 * n)
    (hedge : ∀ a b y, W.graph.pair (Sum.inr a) = Sum.inr b → a ∈ W.legs y → b ∈ W.legs y)
    {l : List (Fin n)} (hl : l.Nodup) (h : W.forgetColours.GlueAdmissible (D.cutDiagram c hl) φ) :
    (W.forgetColours.glueInto (D.cutDiagram c hl) φ h).skeletonClass k
      (cutKinds κ n SiteKind.asterisk) = of k κ D := by
  have hr := exists_eq_iff_of_card hφ hW
  have h0 : ∀ y, (W.forgetColours.glueInto (D.cutDiagram c hl) φ h).numLegs (Sum.inr y) = 0 := by
    intro y
    refine List.length_eq_zero_iff.mpr (List.filterMap_eq_nil_iff.mpr fun x hx =>
      dif_neg fun e => ?_)
    obtain ⟨z, hz, hz'⟩ := (matching_eq_self_iff φ _).mp e
    refine hz' ((hr z).mpr ?_)
    obtain rfl := Sum.inr_injective hz
    change x ∈ [Sum.inr (y, (0 : Fin 2)), Sum.inr (y, 1)] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, rfl⟩
    · exact ⟨_, List.mem_singleton.mp hx⟩
  rw [skeletonClass, dif_pos h0]
  refine of_iso (k := k) (κ := κ) (D := D) ⟨(Equiv.emptySum W.V D.V).symm, leftLegs hr,
    glue_struts_eq_map hφ hW hedge hl _, fun s => SiteKind.SameLegs.of_eq _ ?_⟩
  refine (List.filterMap_map (l := D.legs s)).trans ?_
  exact (List.filterMap_eq_map_iff_forall_eq_some (g := leftLegs hr)).mpr fun d _ =>
    dif_pos (leftLegs hr d).2

omit hφ

variable [CharZero k]

/-- **Struts at the cuts give the diagram back**, once for each way of joining their ends. -/
theorem cutValue_struts (D : TangleDiagram S) (c : Fin n → HalfEdge D.V D.L) :
    cutValue k κ D c (List.nodup_finRange n)
        (List.ofFn fun i => atChord k i (of k _ SmallDiagram.strut)).prod =
      (2 : k) ^ n • of k κ D := by
  classical
  obtain ⟨W, hV, hlen, hedge, hprod⟩ := exists_prod_atChord_strut k (List.finRange n)
  have hlen2 : ∀ y, (W.legs y).length = 2 := fun y => by
    rw [hlen, List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange y)]
  have hsite : ∀ y, Fintype.card {a // W.site a = y} = 2 := fun y => by
    rw [← hlen2 y, ← List.toFinset_card_of_nodup (W.legs_nodup y), Fintype.card_subtype]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    exact ⟨fun h => h ▸ W.mem_legs_site a, fun h => W.site_eq_of_mem h⟩
  have hW : Fintype.card W.L = 2 * n := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv W.site), Fintype.card_sigma,
      Finset.sum_congr rfl fun y _ => hsite y]
    simp [mul_comm]
  rw [List.ofFn_eq_map, hprod]
  refine (gluingPairing_of_of k (cutKinds κ n SiteKind.asterisk) (cutKinds_inr κ)
    (D.cutDiagram c (List.nodup_finRange n)) W).trans ?_
  rw [joinSum, map_sum]
  let P : (W.L ↪ (D.cutDiagram c (List.nodup_finRange n)).L) → Prop := fun φ =>
    ∀ y, ∀ l ∈ W.legs y, φ l ∈ (D.cutDiagram c (List.nodup_finRange n)).legs (Sum.inr y)
  have hP : ∀ φ, P φ → ∀ y, ∀ l ∈ W.legs y, φ l = (Sum.inr (y, 0) : D.L ⊕ Fin n × Fin 2) ∨
      φ l = (Sum.inr (y, 1) : D.L ⊕ Fin n × Fin 2) := fun φ h y l hl => by
    have := h y l hl
    change φ l ∈ [Sum.inr (y, (0 : Fin 2)), Sum.inr (y, 1)] at this
    rcases List.mem_cons.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.mp h)
  have hterm : ∀ φ, TangleSpace.skeletonPart k (cutKinds κ n SiteKind.asterisk)
      (fun y => (cutKinds_inr κ y).imp_right And.left)
      (if h : W.IsJoining (D.cutDiagram c (List.nodup_finRange n)) φ then
        of k (cutKinds κ n SiteKind.asterisk) (W.forgetColours.glueInto _ φ h.2) else 0) =
      if P φ then of k κ D else 0 := fun φ => by
    by_cases h : P φ
    · have hj : W.IsJoining (D.cutDiagram c (List.nodup_finRange n)) φ :=
        ⟨h, glueAdmissible_struts (hP φ h) hW hedge _ List.mem_finRange⟩
      rw [dif_pos hj, if_pos h]
      exact (skeletonPart_of k _ _ _).trans (skeletonClass_struts (hP φ h) k κ hW hedge _ hj.2)
    · rw [dif_neg fun hj => h hj.1, if_neg h, map_zero]
      rfl
  refine Eq.trans (b := ∑ φ, (if P φ then of k κ D else 0 : TangleSpace k κ))
    (Finset.sum_congr rfl fun φ _ => hterm φ) ?_
  have hcount : Fintype.card {φ // P φ} = 2 ^ n := by
    let g : {e : W.L ≃ Fin n × Fin 2 // ∀ a, (e a).1 = W.site a} → {φ // P φ} := fun e =>
      ⟨e.1.toEmbedding.trans ⟨Sum.inr, Sum.inr_injective⟩, fun y a ha => by
        change (Sum.inr (e.1 a) : D.L ⊕ Fin n × Fin 2) ∈ [Sum.inr (y, (0 : Fin 2)), Sum.inr (y, 1)]
        have h := (e.2 a).trans (W.site_eq_of_mem ha)
        generalize e.1 a = m at h ⊢
        obtain ⟨i, b⟩ := m
        obtain rfl : i = y := h
        fin_cases b <;> simp⟩
    have hg : Function.Bijective g := by
      refine ⟨fun e e' h => Subtype.ext (Equiv.ext fun a => ?_), fun φ => ?_⟩
      · exact Sum.inr_injective (DFunLike.congr_fun (congrArg Subtype.val h) a)
      · have hr := exists_eq_iff_of_card (hP φ.1 φ.2) hW
        choose f hf using fun a => (hr (φ.1 a)).mp ⟨a, rfl⟩
        have hf' : Function.Bijective f := by
          refine ⟨fun a b e => φ.1.injective ?_, fun m => ?_⟩
          · exact (hf a).trans ((congrArg Sum.inr e).trans (hf b).symm)
          · obtain ⟨a, ha⟩ := (hr (Sum.inr m)).mpr ⟨m, rfl⟩
            exact ⟨a, Sum.inr_injective ((hf a).symm.trans ha)⟩
        refine ⟨⟨Equiv.ofBijective f hf', fun a => ?_⟩, Subtype.ext (DFunLike.ext _ _ fun a => ?_)⟩
        · change (f a).1 = _
          rcases hP φ.1 φ.2 _ a (W.mem_legs_site a) with h | h <;>
            rw [Sum.inr_injective ((hf a).symm.trans h)]
        · exact (hf a).symm
    rw [← Fintype.card_congr (Equiv.ofBijective g hg),
      Fintype.card_equiv_comp_eq W.site (Prod.fst : Fin n × Fin 2 → Fin n) fun y => by
        rw [hsite, Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := (· = y))),
          Fintype.card_prod, Fintype.card_subtype_eq, Fintype.card_fin],
      Finset.prod_congr rfl fun y _ => congrArg Nat.factorial (hsite y)]
    simp
  rw [← Finset.sum_filter, Finset.sum_const, ← Fintype.card_subtype, ← Nat.cast_smul_eq_nsmul k,
    hcount, Nat.cast_pow, Nat.cast_ofNat]

end Jacobi

end
