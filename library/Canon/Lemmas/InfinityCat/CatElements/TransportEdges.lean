import Canon.Lemmas.InfinityCat.CatElements.TransportLifts
import Canon.Lemmas.InfinityCat.CoCartesianThree

/-!
# The coCartesian edges of elements are the transport edges

The comparison arrow of the long edge of a triangle of elements is, up to invertible edges, the
composite of the transported comparison arrow of the first edge and that of the second.  So a
coCartesian edge, which differs from a transport edge with the same start by an edge over a
degenerate one, is a transport edge.

## Main results

* `InfinityCat.isTransportEdge_δ_one`.
* `InfinityCat.isTransportEdge_of_isCoCartesianEdge`,
  `InfinityCat.isCoCartesianEdge_iff_isTransportEdge`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

namespace InfinityCat

variable {W : SSet.{u}} [Quasicategory W]

open Truncated in
/-- In a quasicategory a triangle with invertible first and long edges has an invertible last
edge. -/
theorem isInvertibleEdge_δ_zero_of_triangle (t : W _⦋2⦌) (h₂ : W.IsInvertibleEdge (W.δ 2 t))
    (h₁ : W.IsInvertibleEdge (W.δ 1 t)) : W.IsInvertibleEdge (W.δ 0 t) := by
  obtain ⟨_, _, _, a, b, c, h, rfl⟩ := SSet.Edge.CompStruct.exists_of_simplex t
  rw [h.d₂, SSet.isInvertibleEdge_iff_isIso_homMk] at h₂
  rw [h.d₁, SSet.isInvertibleEdge_iff_isIso_homMk,
    ← HomotopyCategory.homMk_comp_homMk h.toTruncated] at h₁
  rw [h.d₀, SSet.isInvertibleEdge_iff_isIso_homMk]
  exact IsIso.of_isIso_comp_left (HomotopyCategory.homMk a.toTruncated) _

open Truncated in
/-- An edge that is the first edge of one triangle and the last edge of another, both with
invertible long edges, is invertible. -/
theorem isInvertibleEdge_of_two_triangles (t t' : W _⦋2⦌) (h : W.δ 2 t = W.δ 0 t')
    (h₁ : W.IsInvertibleEdge (W.δ 1 t)) (h₁' : W.IsInvertibleEdge (W.δ 1 t')) :
    W.IsInvertibleEdge (W.δ 0 t') := by
  obtain ⟨x₀, x₁, x₂, a, b, c, H, rfl⟩ := SSet.Edge.CompStruct.exists_of_simplex t
  obtain ⟨y₀, y₁, y₂, a', b', c', H', rfl⟩ := SSet.Edge.CompStruct.exists_of_simplex t'
  rw [H.d₂, H'.d₀] at h
  obtain rfl : x₀ = y₁ := a.src_eq.symm.trans ((congrArg _ h).trans b'.src_eq)
  obtain rfl : x₁ = y₂ := a.tgt_eq.symm.trans ((congrArg _ h).trans b'.tgt_eq)
  obtain rfl : a = b' := SSet.Edge.ext h
  rw [H.d₁, SSet.isInvertibleEdge_iff_isIso_homMk,
    ← HomotopyCategory.homMk_comp_homMk H.toTruncated] at h₁
  rw [H'.d₁, SSet.isInvertibleEdge_iff_isIso_homMk,
    ← HomotopyCategory.homMk_comp_homMk H'.toTruncated] at h₁'
  rw [H'.d₀, SSet.isInvertibleEdge_iff_isIso_homMk]
  have : IsSplitMono (HomotopyCategory.homMk a.toTruncated) :=
    ⟨⟨⟨HomotopyCategory.homMk b.toTruncated ≫
      inv (HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated),
      (Category.assoc _ _ _).symm.trans (IsIso.hom_inv_id _)⟩⟩⟩
  have : IsSplitEpi (HomotopyCategory.homMk a.toTruncated) :=
    ⟨⟨⟨inv (HomotopyCategory.homMk a'.toTruncated ≫ HomotopyCategory.homMk a.toTruncated) ≫
      HomotopyCategory.homMk a'.toTruncated,
      (Category.assoc _ _ _).trans (IsIso.inv_hom_id _)⟩⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

variable {K : SSet.{u}} {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}

namespace Triangle

/-- The first vertex of a triangle. -/
abbrev v₀ : Idx.{u} (op ⦋2⦌) :=
  ⟨(0 : Fin 3)⟩

/-- The middle vertex of a triangle. -/
abbrev v₁ : Idx.{u} (op ⦋2⦌) :=
  ⟨(1 : Fin 3)⟩

/-- The last vertex of a triangle. -/
abbrev v₂ : Idx.{u} (op ⦋2⦌) :=
  ⟨(2 : Fin 3)⟩

/-- The stages at the last vertex of a triangle, in their order: from the first vertex, from
it through the middle one, from the middle one, from the last one. -/
def stage : Fin 4 → Stage (SimplicialThickening.mk (v₂.{u})) :=
  ![Stage.short v₀ (Fin.zero_le _), (Stage.short v₀ (Fin.zero_le _)).addVertex v₁,
    Stage.short v₁ (Fin.le_last _), Stage.short v₂ le_rfl]

theorem stage_mono : Monotone (stage.{u}) := by
  refine Fin.monotone_iff_le_succ.2 fun l => ?_
  have h01 : (v₀.{u}) < v₁ := show (0 : Fin 3) < 1 by decide
  have h12 : (v₁.{u}) < v₂ := show (1 : Fin 3) < 2 by decide
  fin_cases l
  · exact Stage.le_iff.2 ⟨le_rfl, fun t ht _ => Or.inl ht⟩
  · refine Stage.le_iff.2 ⟨h01.le, fun t ht hle => ?_⟩
    rcases Stage.mem_addVertex.1 ht with ht | ⟨rfl, -⟩
    · rcases Stage.mem_short.1 ht with rfl | rfl
      · exact absurd hle (not_le.2 h01)
      · exact Stage.mem_short.2 (Or.inr rfl)
    · exact Stage.mem_short.2 (Or.inl rfl)
  · refine Stage.le_iff.2 ⟨h12.le, fun t ht hle => ?_⟩
    rcases Stage.mem_short.1 ht with rfl | rfl
    · exact absurd hle (not_le.2 h12)
    · exact Stage.mem_short.2 (Or.inr rfl)

/-- An edge of stages at the last vertex of a triangle. -/
def edge (a b : Fin 4) (h : a ≤ b) : (StageChains (v₂.{u})).obj (op ⦋1⦌) :=
  ComposableArrows.mk₁ (homOfLE (stage_mono h))

/-- A triangle of stages at the last vertex of a triangle. -/
def triangle (a b c : Fin 4) (hab : a ≤ b) (hbc : b ≤ c) :
    (StageChains (v₂.{u})).obj (op ⦋2⦌) :=
  ComposableArrows.mk₂ (homOfLE (stage_mono hab)) (homOfLE (stage_mono hbc))

variable (a b c : Fin 4) (hab : a ≤ b) (hbc : b ≤ c)

theorem δ_two_triangle :
    (StageChains (v₂.{u})).map (SimplexCategory.δ (2 : Fin 3)).op (triangle a b c hab hbc) =
      edge a b hab :=
  CategoryTheory.Functor.ext (fun l => by fin_cases l <;> rfl) fun _ _ _ => Subsingleton.elim _ _

theorem δ_one_triangle :
    (StageChains (v₂.{u})).map (SimplexCategory.δ (1 : Fin 3)).op (triangle a b c hab hbc) =
      edge a c (hab.trans hbc) :=
  CategoryTheory.Functor.ext (fun l => by fin_cases l <;> rfl) fun _ _ _ => Subsingleton.elim _ _

theorem δ_zero_triangle :
    (StageChains (v₂.{u})).map (SimplexCategory.δ (0 : Fin 3)).op (triangle a b c hab hbc) =
      edge b c hbc :=
  CategoryTheory.Functor.ext (fun l => by fin_cases l <;> rfl) fun _ _ _ => Subsingleton.elim _ _

variable (T : (catElements p).obj (op ⦋2⦌))

/-- The last value of a triangle of elements. -/
noncomputable abbrev last : CatObj.{u} :=
  (simplexValue p T.1).obj ⟨v₂⟩

/-- The triangle of values of a triangle of elements. -/
noncomputable def value : (last T).carrier _⦋2⦌ :=
  catValue T v₂ (triangle a b c hab hbc)

theorem δ_two_value : (last T).carrier.δ 2 (value a b c hab hbc T) =
    catValue T v₂ (edge a b hab) :=
  (catValue_map T v₂ _ _).symm.trans (congrArg (catValue T v₂) (δ_two_triangle a b c hab hbc))

theorem δ_one_value : (last T).carrier.δ 1 (value a b c hab hbc T) =
    catValue T v₂ (edge a c (hab.trans hbc)) :=
  (catValue_map T v₂ _ _).symm.trans (congrArg (catValue T v₂) (δ_one_triangle a b c hab hbc))

theorem δ_zero_value : (last T).carrier.δ 0 (value a b c hab hbc T) =
    catValue T v₂ (edge b c hbc) :=
  (catValue_map T v₂ _ _).symm.trans (congrArg (catValue T v₂) (δ_zero_triangle a b c hab hbc))

/-- The comparison arrow of the last edge of a triangle. -/
theorem sigma_δ_zero :
    (⟨_, catValue ((catElements p).δ 0 T) edgeEnd.as transportStep⟩ :
      Σ X : CatObj.{u}, X.carrier.obj (op ⦋1⦌)) =
      ⟨_, catValue T v₂ (edge 2 3 (by decide))⟩ := by
  refine (catValue_push (SimplexCategory.δ (0 : Fin 3)).op T _ _).trans
    (catValue_congr rfl (StageChains.sigma_ext rfl (fun l => ?_) fun l => ?_))
  · fin_cases l <;> rfl
  · fin_cases l
    · exact Set.image_pair _ _ _
    · exact Set.image_singleton.trans (Set.pair_eq_singleton _).symm

/-- The comparison arrow of the long edge of a triangle. -/
theorem sigma_δ_one :
    (⟨_, catValue ((catElements p).δ 1 T) edgeEnd.as transportStep⟩ :
      Σ X : CatObj.{u}, X.carrier.obj (op ⦋1⦌)) =
      ⟨_, catValue T v₂ (edge 0 3 (by decide))⟩ := by
  refine (catValue_push (SimplexCategory.δ (1 : Fin 3)).op T _ _).trans
    (catValue_congr rfl (StageChains.sigma_ext rfl (fun l => ?_) fun l => ?_))
  · fin_cases l <;> rfl
  · fin_cases l
    · exact Set.image_pair _ _ _
    · exact Set.image_singleton.trans (Set.pair_eq_singleton _).symm

/-- The comparison arrow of the first edge, at the middle vertex. -/
noncomputable def firstStep : (StageChains (v₁.{u})).obj (op ⦋1⦌) :=
  StageChains.push (idxMap (SimplexCategory.δ (2 : Fin 3)).op) (transportStep.{u})

theorem comp_firstStep :
    StageChains.comp (firstStep.{u})
      (Chains.edge v₁ v₂ (Fin.le_last _) (op ⦋1⦌)) = edge 1 2 (by decide) := by
  refine StageChains.ext (fun l => ?_) fun l => ?_
  · fin_cases l <;> rfl
  · fin_cases l
    · refine Set.ext fun t => ⟨fun _ => ?_, fun _ => ?_⟩
      · obtain ⟨t⟩ := t
        fin_cases t
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨rfl, Fin.zero_le _, Fin.le_last _⟩
        · exact Or.inl (Or.inr rfl)
      · obtain ⟨t⟩ := t
        fin_cases t
        · exact Or.inl ⟨_, Or.inl rfl, rfl⟩
        · exact Or.inl ⟨_, Or.inr rfl, rfl⟩
        · exact Or.inr (Or.inr rfl)
    · refine Set.ext fun t => ⟨fun ht => ?_, fun ht => ?_⟩
      · rcases ht with ⟨s, hs, rfl⟩ | ht
        · obtain rfl : s = edgeEnd.as := hs
          exact Or.inl rfl
        · exact ht
      · exact Or.inr ht

/-- The transported comparison arrow of the first edge of a triangle. -/
theorem sigma_δ_two :
    (⟨_, catValue ((catElements p).δ 2 T) edgeEnd.as transportStep⟩ :
      Σ X : CatObj.{u}, X.carrier.obj (op ⦋1⦌)) = ⟨_, catValue T v₁ firstStep⟩ :=
  catValue_push (SimplexCategory.δ (2 : Fin 3)).op T _ _

/-- Over a totally degenerate simplex the comparison arrow of the first edge is not changed by
the transport. -/
theorem sigma_first_of_degenerate {s : K _⦋0⦌}
    (hT : T.1 = K.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op s) :
    (⟨_, catValue ((catElements p).δ 2 T) edgeEnd.as transportStep⟩ :
      Σ X : CatObj.{u}, X.carrier.obj (op ⦋1⦌)) =
      ⟨_, catValue T v₂ (edge 1 2 (by decide))⟩ := by
  rw [sigma_δ_two, ← comp_firstStep, catValue_comp]
  exact (sigma_act_of_degenerate hT _ _).symm

/-- The values at the last vertex at edges through the first vertex are invertible. -/
theorem isInvertibleEdge_zero_one :
    (last T).carrier.IsInvertibleEdge (catValue T v₂ (edge 0 1 (by decide))) := by
  have hthr : StageChains.Through v₀ (edge.{u} 0 1 (by decide)) := fun l => by
    fin_cases l
    · exact Or.inl rfl
    · exact Or.inl (Or.inl rfl)
  rw [← StageChains.comp_cutLeft_cutRight hthr, catValue_comp]
  refine CatObj.isInvertibleEdge_act _ (isInvertibleEdge_catValue_of_eq T _ ?_)
  have hsub : ∀ a : Stage (SimplicialThickening.mk (v₀.{u})), a.start.as = v₀ := fun a =>
    le_antisymm (SimplicialThickening.Path.le a.path) (Fin.zero_le _)
  refine stage_ext ((hsub _).trans (hsub _).symm) (Set.ext fun t => ⟨fun ht => ?_, fun ht => ?_⟩)
  · obtain rfl : t = v₀ := le_antisymm (Stage.path _ |>.le_right t ht) (Fin.zero_le _)
    exact (Stage.path _).right
  · obtain rfl : t = v₀ := le_antisymm (Stage.path _ |>.le_right t ht) (Fin.zero_le _)
    exact (Stage.path _).right

/-- The comparison arrow of the long edge is invertible exactly when the one composed of the
transported comparison arrow of the first edge and the one of the last edge is. -/
theorem isTransportEdge_δ_one_iff :
    IsTransportEdge CatObj.forget p ((catElements p).δ 1 T) ↔
      (last T).carrier.IsInvertibleEdge (catValue T v₂ (edge 1 3 (by decide))) := by
  have h01 := isInvertibleEdge_zero_one T
  rw [← δ_two_value 0 1 3 (by decide) (by decide) T] at h01
  constructor
  · intro h
    have h03 : (last T).carrier.IsInvertibleEdge (catValue T v₂ (edge 0 3 (by decide))) :=
      CatObj.isInvertibleEdge_congr (sigma_δ_one T) h
    rw [← δ_one_value 0 1 3 (by decide) (by decide) T] at h03
    rw [← δ_zero_value 0 1 3 (by decide) (by decide) T]
    exact isInvertibleEdge_δ_zero_of_triangle _ h01 h03
  · intro h
    rw [← δ_zero_value 0 1 3 (by decide) (by decide) T] at h
    have h03 := isInvertibleEdge_δ_one _ h01 h
    rw [δ_one_value] at h03
    exact CatObj.isInvertibleEdge_congr (sigma_δ_one T).symm h03

end Triangle

open Triangle in
/-- The long edge of a triangle of two transport edges is a transport edge. -/
theorem isTransportEdge_δ_one (T : (catElements p).obj (op ⦋2⦌))
    (h₂ : IsTransportEdge CatObj.forget p ((catElements p).δ 2 T))
    (h₀ : IsTransportEdge CatObj.forget p ((catElements p).δ 0 T)) :
    IsTransportEdge CatObj.forget p ((catElements p).δ 1 T) := by
  rw [isTransportEdge_δ_one_iff]
  have h12 : (last T).carrier.IsInvertibleEdge (catValue T v₂ (edge 1 2 (by decide))) := by
    rw [← comp_firstStep, catValue_comp]
    exact CatObj.isInvertibleEdge_act _ (CatObj.isInvertibleEdge_congr (sigma_δ_two T) h₂)
  have h23 : (last T).carrier.IsInvertibleEdge (catValue T v₂ (edge 2 3 (by decide))) :=
    CatObj.isInvertibleEdge_congr (sigma_δ_zero T) h₀
  rw [← δ_two_value 1 2 3 (by decide) (by decide) T] at h12
  rw [← δ_zero_value 1 2 3 (by decide) (by decide) T] at h23
  have h := isInvertibleEdge_δ_one _ h12 h23
  rwa [δ_one_value] at h

/-- A degenerate edge of elements is a transport edge. -/
theorem isTransportEdge_σ (x : (catElements p) _⦋0⦌) :
    IsTransportEdge CatObj.forget p ((catElements p).σ 0 x) := by
  refine CatObj.isInvertibleEdge_congr
    (catValue_push (SimplexCategory.σ (0 : Fin 1)).op x edgeEnd.as transportStep).symm
    (isInvertibleEdge_catValue_of_eq x _ ?_)
  have hstart : ∀ a : Idx.{u} (op ⦋0⦌), a = ⟨(0 : Fin 1)⟩ := fun a =>
    ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
  refine stage_ext ((hstart _).trans (hstart _).symm) (Set.ext fun t => ?_)
  rw [hstart t]
  exact iff_of_true (hstart (Stage.start _).as ▸ (Stage.path _).left)
    (hstart (Stage.start _).as ▸ (Stage.path _).left)

open Triangle in
/-- Two edges over a degenerate edge that are, in both orders, the last edges of triangles on
transport edges and between which there is a triangle on a transport edge: the first is a
transport edge. -/
theorem isTransportEdge_δ_zero_of_triangles (T T' : (catElements p).obj (op ⦋2⦌)) {s : K _⦋0⦌}
    (hT : T.1 = K.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op s)
    (h : (catElements p).δ 2 T = (catElements p).δ 0 T')
    (hT₁ : IsTransportEdge CatObj.forget p ((catElements p).δ 1 T))
    (hT'₁ : IsTransportEdge CatObj.forget p ((catElements p).δ 1 T')) :
    IsTransportEdge CatObj.forget p ((catElements p).δ 0 T') := by
  rw [isTransportEdge_δ_one_iff] at hT₁ hT'₁
  have hs : (⟨_, catValue T v₂ (edge 1 2 (by decide))⟩ :
      Σ X : CatObj.{u}, X.carrier.obj (op ⦋1⦌)) = ⟨_, catValue T' v₂ (edge 2 3 (by decide))⟩ :=
    (sigma_first_of_degenerate T hT).symm.trans
      ((catValue_congr h rfl).trans (sigma_δ_zero T'))
  have hX : last T = last T' := congrArg Sigma.fst hs
  let t : (last T').carrier _⦋2⦌ :=
    CatObj.castPt hX (value 1 2 3 (by decide) (by decide) T)
  have ht : ∀ i : Fin 3, (⟨_, (last T').carrier.δ i t⟩ :
      Σ X : CatObj.{u}, X.carrier.obj (op ⦋1⦌)) =
      ⟨_, (last T).carrier.δ i (value 1 2 3 (by decide) (by decide) T)⟩ := fun i =>
    CatObj.map_congr (SimplexCategory.δ i).op (CatObj.mk_castPt hX _)
  refine CatObj.isInvertibleEdge_congr (sigma_δ_zero T').symm ?_
  rw [← δ_zero_value 1 2 3 (by decide) (by decide) T']
  refine isInvertibleEdge_of_two_triangles t _ (CatObj.eq_of_sigma_eq ?_) ?_ ?_
  · refine (ht 2).trans ?_
    rw [δ_two_value, δ_zero_value]
    exact hs
  · refine CatObj.isInvertibleEdge_congr (ht 1).symm ?_
    rw [δ_one_value]
    exact hT₁
  · rw [δ_one_value]
    exact hT'₁

variable (p) in
/-- A coCartesian edge of elements is a transport edge. -/
theorem isTransportEdge_of_isCoCartesianEdge {c : (catElements p) _⦋1⦌}
    (hc : IsCoCartesianEdge (catElements.proj p) c) : IsTransportEdge CatObj.forget p c := by
  let π := catElements.proj p
  let f : K _⦋1⦌ := π.app _ c
  obtain ⟨c', hs, hf, hc'⟩ := exists_transportEdge_lift p ((catElements p).δ 1 c) f
    (δ_naturality_apply π 1 c).symm
  have hc'C := isCoCartesianEdge_of_isTransportEdge p hc'
  have hd₂ : K.δ 2 (K.σ 1 f) = f := δ_comp_σ_succ_apply (i := (1 : Fin 2)) f
  have hd₁ : K.δ 1 (K.σ 1 f) = f := δ_comp_σ_self_apply (i := (1 : Fin 2)) f
  obtain ⟨T, hT₂, hT₁, hTb⟩ := hc'C.exists_two_simplex c hs.symm (K.σ 1 f)
    (hd₂.trans hf.symm) hd₁
  obtain ⟨T', hT'₂, hT'₁, hT'b⟩ := hc.exists_two_simplex c' hs (K.σ 1 f) hd₂ (hd₁.trans hf.symm)
  obtain ⟨ρ, hρ₁, hρ₂, hρ₃, hρb⟩ := hc.exists_three_simplex T ((catElements p).σ 1 c) T' hT'₂
    ((δ_comp_σ_succ_apply (i := (1 : Fin 2)) c).trans hT'₂.symm) (hT₂.trans hT'₁.symm)
    (hT₁.trans (δ_comp_σ_self_apply (i := (1 : Fin 2)) c).symm)
    (K.σ 2 (K.σ 1 f))
    (((δ_comp_σ_of_le_apply (i := (1 : Fin 3)) (j := (1 : Fin 2)) le_rfl _).trans
      (congrArg (K.σ 1) hd₁)).trans hTb.symm)
    ((δ_comp_σ_self_apply (i := (2 : Fin 3)) _).trans (σ_naturality_apply π 1 c).symm)
    ((δ_comp_σ_succ_apply (i := (2 : Fin 3)) _).trans hT'b.symm)
  let T₀ := (catElements p).δ 0 ρ
  have hT₀b : T₀.1 = K.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op (K.δ 0 f) := by
    refine (δ_naturality_apply π 0 ρ).trans ?_
    change K.map _ (π.app _ ρ) = _
    rw [hρb]
    change K.map _ (K.map _ (K.map _ f)) = K.map _ (K.map _ f)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
    refine congrArg (fun φ => K.map φ f) (Quiver.Hom.unop_inj ?_)
    ext i
    fin_cases i <;> rfl
  have hg : (catElements p).δ 2 T₀ = (catElements p).δ 0 T' :=
    (δ_comp_δ_apply (i := (0 : Fin 3)) (j := 2) (Fin.zero_le _) ρ).symm.trans
      (congrArg ((catElements p).δ 0) hρ₃)
  have hh : (catElements p).δ 0 T₀ = (catElements p).δ 0 T :=
    (δ_comp_δ_self_apply (i := (0 : Fin 3)) ρ).trans (congrArg ((catElements p).δ 0) hρ₁)
  have hid : IsTransportEdge CatObj.forget p ((catElements p).δ 1 T₀) := by
    have e : (catElements p).δ 1 T₀ = (catElements p).σ 0 ((catElements p).δ 0 c) :=
      ((δ_comp_δ_apply (i := (0 : Fin 3)) (j := 1) (Fin.zero_le _) ρ).symm.trans
        (congrArg ((catElements p).δ 0) hρ₂)).trans
          (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl c)
    rw [e]
    exact isTransportEdge_σ _
  have hgT : IsTransportEdge CatObj.forget p ((catElements p).δ 0 T') :=
    isTransportEdge_δ_zero_of_triangles T₀ T' hT₀b hg hid (hT'₁.symm ▸ hc')
  have hhT : IsTransportEdge CatObj.forget p ((catElements p).δ 0 T₀) := by
    have h13 := (Triangle.isTransportEdge_δ_one_iff T₀).1 hid
    have h12 : (Triangle.last T₀).carrier.IsInvertibleEdge
        (catValue T₀ Triangle.v₂ (Triangle.edge 1 2 (by decide))) :=
      CatObj.isInvertibleEdge_congr (Triangle.sigma_first_of_degenerate T₀ hT₀b)
        (hg.symm ▸ hgT)
    rw [← Triangle.δ_one_value 1 2 3 (by decide) (by decide) T₀] at h13
    rw [← Triangle.δ_two_value 1 2 3 (by decide) (by decide) T₀] at h12
    refine CatObj.isInvertibleEdge_congr (Triangle.sigma_δ_zero T₀).symm ?_
    rw [← Triangle.δ_zero_value 1 2 3 (by decide) (by decide) T₀]
    exact isInvertibleEdge_δ_zero_of_triangle _ h12 h13
  exact hT₁ ▸ isTransportEdge_δ_one T (hT₂.symm ▸ hc') (hh ▸ hhT)

variable (p) in
/-- The coCartesian edges of elements are the transport edges. -/
theorem isCoCartesianEdge_iff_isTransportEdge {c : (catElements p) _⦋1⦌} :
    IsCoCartesianEdge (catElements.proj p) c ↔ IsTransportEdge CatObj.forget p c :=
  ⟨isTransportEdge_of_isCoCartesianEdge p, isCoCartesianEdge_of_isTransportEdge p⟩

end InfinityCat
