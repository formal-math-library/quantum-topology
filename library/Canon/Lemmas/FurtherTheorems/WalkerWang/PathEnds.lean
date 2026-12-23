/-
The ends of an open string.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathTransfer
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathVertices
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.EmptyEnds

/-!
# The ends of an open string

At the vertices of an open path a string that is laid along it changes the states. The new states
are those of a configuration, which differs from the old one on the path alone.

## Main definitions

* `FurtherNotions.BoundaryStrings.StringPath.AgreeOff`: configurations that agree away from a path.
* `FurtherNotions.BoundaryStrings.StringPath.layOp`: the operator of a string with any junctions.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.isLaid_stop`: the transfer matrix of an open path has
  orthonormal columns where the junction fits at the start, and lays the string up to the end.
* `FurtherNotions.BoundaryStrings.StringPath.exists_config`: the states in which a string has been laid
  are those of a configuration.
* `FurtherNotions.BoundaryStrings.StringPath.layOp_apply`: the amplitudes after a string has been laid.
-/

set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.PlaquetteCurves
  FurtherTheorems.WalkerWang

namespace FurtherNotions.BoundaryStrings.StringPath

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {Q : Type*} {K : PlaquetteCurves Γ Q} {C : StringPath K}
  {T : FusionTheory M} {B : T.Braiding} {b : {dir : E → D // Γ.IsBranching dir}} {s : M}

omit [Fintype M] [DecidableEq M] [DecidableEq E] in
/-- The path passes the vertices of its points. -/
theorem vert_mem_vertices {x : Γ.SidePoint K.mid K.corner} (hx : x ∈ C.start :: C.inner) :
    Γ.vert x.1 ∈ C.vertices :=
  List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, rfl⟩)

omit [Fintype M] [DecidableEq M] [DecidableEq E] in
/-- The source and the target of an open path are none of the vertices that it passes. -/
theorem ends_notMem_vertices (hC : C.stop ≠ C.start) :
    Γ.vert (Γ.flip C.start.1) ∉ C.vertices ∧ Γ.vert C.stop.1 ∉ C.vertices := by
  have h := C.closed_or_open.resolve_left hC
  rw [← C.source_eq, ← C.target_eq]
  constructor <;> intro hv <;> obtain ⟨x, hx, hxv⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
  exacts [(h x hx).2.1 hxv, (h x hx).2.2 hxv]

omit [Fintype M] [DecidableEq M] [DecidableEq V] [DecidableEq E] in
/-- An open path passes no edge twice, up to its end. -/
theorem pairwise_edge_ne (hC : C.stop ≠ C.start) : (C.start :: (C.inner ++ [C.stop])).Pairwise
    fun x y => x.2.1 = false → y.2.1 = false → Γ.edge x.1 ≠ Γ.edge y.1 := by
  rw [← List.cons_append, List.pairwise_append]
  refine ⟨C.once, List.pairwise_singleton _ _, fun x hx y hy h₁ _ => ?_⟩
  obtain rfl := List.mem_singleton.1 hy
  exact ((C.closed_or_open.resolve_left hC) x hx).1 h₁

/-- The labels of the edges of a configuration on the outer side of the string at its start, where
the junction `ψ` has the string. -/
def startLabels (C : StringPath K) (b : {dir : E → D // Γ.IsBranching dir})
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) (ψ : Σ a b c, T.V a b c) : E → M :=
  Function.update (fun e => T.dartLabel Γ c (b.1 e)) (Γ.edge C.start.1)
    (T.outerLabel Γ b (C.start.1, K.sideOfEnd b C.start) ψ)

/-- At the start of an open path the string is laid when its junction fits. -/
theorem isLaid_start (hC : C.stop ≠ C.start) {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    {X : C.vertices → Σ a b c, T.V a b c}
    (hX : ∀ w : C.vertices, localConfig Γ b.1 c w = stateConfig Γ b.1 w (X w))
    {ψ : Σ a b c, T.V a b c} (hψ : T.Fits Γ b s (C.start.1, K.sideOfEnd b C.start)
      (X ⟨_, vert_mem_vertices List.mem_cons_self⟩, ψ)) :
    IsLaid b s (startLabels C b c ψ) C.vertices ∅ (C.start.1, K.sideOfEnd b C.start) (X, ψ) := by
  have hold : ∀ (w : C.vertices) d, Γ.vert d = w →
      T.frameLabel Γ b (C.start.1, K.sideOfEnd b C.start) (X w, ψ) d =
        startLabels C b c ψ (Γ.edge d) := by
    intro w d hd
    by_cases h : d = C.start.1
    · subst h
      rw [frameLabel, if_pos rfl, startLabels, Function.update_self]
    · have he : Γ.edge d ≠ Γ.edge C.start.1 := fun he => by
        rcases (Γ.edge_eq_iff _ _).1 he with h' | h'
        · exact h h'.symm
        · refine (ends_notMem_vertices hC).1 ?_
          rw [h', Γ.flip_flip, hd]
          exact w.2
      rw [frameLabel, if_neg h, startLabels, Function.update_of_ne he]
      exact (congrFun (congrArg Prod.fst (hX w)) ⟨d, hd⟩).symm
  refine ⟨fun w hw => ?_, fun w d hd _ => hold w d hd, fun w w' d hd hd' => ?_⟩
  · obtain rfl : w = ⟨_, vert_mem_vertices List.mem_cons_self⟩ := Subtype.ext hw.symm
    exact hψ
  · rw [hold w d hd, hold w' _ hd', Γ.edge_flip_apply]

/-- **The transfer matrix of an open path** has an orthonormal column at the states of a
configuration and a junction that fits at the start, and lays the string up to the end. -/
theorem isLaid_stop (hC : C.stop ≠ C.start) {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    {X : C.vertices → Σ a b c, T.V a b c}
    (hX : ∀ w : C.vertices, localConfig Γ b.1 c w = stateConfig Γ b.1 w (X w))
    {ψ : Σ a b c, T.V a b c} (hψ : T.Fits Γ b s (C.start.1, K.sideOfEnd b C.start)
      (X ⟨_, vert_mem_vertices List.mem_cons_self⟩, ψ)) :
    (∀ Z, ((C.transferMatrix T B b s).conjTranspose * C.transferMatrix T B b s) (X, ψ) Z =
      if (X, ψ) = Z then 1 else 0) ∧
    ∀ U, C.transferMatrix T B b s U (X, ψ) ≠ 0 →
      IsLaid b s (startLabels C b c ψ) C.vertices
        {e | ∃ x ∈ C.inner, x.2.1 = false ∧ Γ.edge x.1 = e}
        (Γ.flip C.stop.1, !K.sideOfEnd b C.stop) U :=
  isLaid_path C.ends_mid.2 C.inner C.start ∅ (X, ψ) (C.isChain.imp fun _ _ => next_eq)
    (pairwise_edge_ne hC) (fun _ => vert_mem_vertices) (fun x hx hx0 => ⟨x, hx, hx0, rfl⟩)
    (Set.empty_subset _) (fun _ _ _ => id) (isLaid_start hC hX hψ)

omit [DecidableEq E] in
/-- The junction at the start of a non-zero entry fits there. -/
theorem fits_start (hC : C.stop ≠ C.start)
    {U Z : (C.vertices → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)}
    (h : C.transferMatrix T B b s U Z ≠ 0) :
    T.Fits Γ b s (C.start.1, K.sideOfEnd b C.start)
      (Z.1 ⟨_, vert_mem_vertices List.mem_cons_self⟩, Z.2) :=
  StringPath.fits_of_prod_ne_zero C.ends_mid.2 C.inner C.start Z (C.isChain.imp fun _ _ => next_eq)
    (pairwise_edge_ne hC) (fun _ => vert_mem_vertices) h

/-- Two configurations agree at the edges along which a path does not run and at the vertices that
it does not pass. -/
def AgreeOff (C : StringPath K) (b : {dir : E → D // Γ.IsBranching dir})
    (c' c : (x : E ⊕ V) → T.SiteBasis Γ x) : Prop :=
  (∀ e, (∀ x ∈ C.stop :: C.start :: C.inner, x.2.1 = false → Γ.edge x.1 ≠ e) →
      T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e)) ∧
    ∀ v, v ∉ C.vertices → c' (Sum.inr v) = c (Sum.inr v)

omit [DecidableEq E] in
/-- Agreement off a path is symmetric. -/
theorem AgreeOff.symm {c' c : (x : E ⊕ V) → T.SiteBasis Γ x} (h : C.AgreeOff b c' c) :
    C.AgreeOff b c c' :=
  ⟨fun e he => (h.1 e he).symm, fun v hv => (h.2 v hv).symm⟩

omit [DecidableEq E] in
/-- Agreement off a path is transitive. -/
theorem AgreeOff.trans {c'' c' c : (x : E ⊕ V) → T.SiteBasis Γ x} (h : C.AgreeOff b c'' c')
    (h' : C.AgreeOff b c' c) : C.AgreeOff b c'' c :=
  ⟨fun e he => (h.1 e he).trans (h'.1 e he), fun v hv => (h.2 v hv).trans (h'.2 v hv)⟩

omit [DecidableEq E] in
/-- A configuration is determined by one that agrees with it off the path and by its labels and
states at the vertices of the path. -/
theorem AgreeOff.eq {c' c : (x : E ⊕ V) → T.SiteBasis Γ x} (h : C.AgreeOff b c' c)
    (hv : ∀ w : C.vertices, localConfig Γ b.1 c' w = localConfig Γ b.1 c w) : c' = c := by
  have hlab : ∀ e, T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e) := by
    intro e
    by_cases he : ∃ d, Γ.edge d = e ∧ Γ.vert d ∈ C.vertices
    · obtain ⟨d, rfl, hd⟩ := he
      exact congrFun (congrArg Prod.fst (hv ⟨_, hd⟩)) ⟨d, rfl⟩
    · refine h.1 e fun x hx hx0 hxe => he ?_
      rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨y, hy, hyv⟩ := C.exists_vert_flip_eq (y := C.stop) (by simp) hx0
        exact ⟨_, (Γ.edge_flip_apply _).trans hxe, hyv ▸ vert_mem_vertices hy⟩
      · exact ⟨_, hxe, vert_mem_vertices hx⟩
  refine localConfig_injective b.2 (funext fun v => ?_)
  by_cases hv' : v ∈ C.vertices
  · exact hv ⟨v, hv'⟩
  · exact Prod.ext (funext fun d => hlab _) (h.2 v hv')

/-- The states in which a string has been laid along an open path are those of a configuration. -/
theorem exists_config (hC : C.stop ≠ C.start) {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    {ψ : Σ a b c, T.V a b c} {U : (C.vertices → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)}
    (hU : IsLaid b s (startLabels C b c ψ) C.vertices
      {e | ∃ x ∈ C.inner, x.2.1 = false ∧ Γ.edge x.1 = e}
      (Γ.flip C.stop.1, !K.sideOfEnd b C.stop) U) :
    ∃ c', C.AgreeOff b c' c ∧
      (∀ w : C.vertices, localConfig Γ b.1 c' w = stateConfig Γ b.1 w (U.1 w)) ∧
      T.dartLabel Γ c' (b.1 (Γ.edge C.start.1)) =
        T.outerLabel Γ b (C.start.1, K.sideOfEnd b C.start) ψ ∧
      T.dartLabel Γ c' (b.1 (Γ.edge C.stop.1)) =
        T.outerLabel Γ b (C.stop.1, K.sideOfEnd b C.stop) U.2 := by
  classical
  obtain ⟨hsrc, htgt⟩ := ends_notMem_vertices hC
  have honce := List.pairwise_cons.1 (pairwise_edge_ne hC)
  -- the labels at the vertices of the path
  have hstate : ∀ (w : C.vertices) d, Γ.vert d = w → d ≠ Γ.flip C.stop.1 →
      stateLabel Γ b.1 (U.1 w) d = T.frameLabel Γ b (Γ.flip C.stop.1, !K.sideOfEnd b C.stop)
        (U.1 w, U.2) d := fun w d _ h => (if_neg h).symm
  let lam : D → M := fun d =>
    if h : Γ.vert d ∈ C.vertices then stateLabel Γ b.1 (U.1 ⟨_, h⟩) d
    else if h : Γ.vert (Γ.flip d) ∈ C.vertices then stateLabel Γ b.1 (U.1 ⟨_, h⟩) (Γ.flip d)
    else T.dartLabel Γ c (b.1 (Γ.edge d))
  have hflip : ∀ d, lam (Γ.flip d) = lam d := by
    intro d
    by_cases h₁ : Γ.vert d ∈ C.vertices <;> by_cases h₂ : Γ.vert (Γ.flip d) ∈ C.vertices
    · have h := hU.agree ⟨_, h₁⟩ ⟨_, h₂⟩ d rfl rfl
      rw [← hstate _ _ rfl, ← hstate _ _ rfl] at h
      · simp only [lam, dif_pos h₁, dif_pos h₂, h]
      · exact fun h => htgt (Γ.flip.injective h ▸ h₁)
      · exact fun h => htgt (by rwa [h, Γ.flip_flip] at h₂)
    all_goals simp [lam, h₁, h₂, Γ.flip_flip, Γ.edge_flip_apply]
  let ℓ : ∀ v, T.LocalConfig Γ v := fun v =>
    if h : v ∈ C.vertices then stateConfig Γ b.1 v (U.1 ⟨v, h⟩)
    else (fun d => lam d.1, c (Sum.inr v))
  have hℓ : ∀ d, (ℓ (Γ.vert d)).1 ⟨d, rfl⟩ = lam d := by
    intro d
    by_cases h : Γ.vert d ∈ C.vertices
    · simp only [ℓ, lam, dif_pos h, stateConfig]
    · simp only [ℓ, dif_neg h]
  obtain ⟨c', hc'⟩ := exists_localConfig_eq b.2 T.dual_dual ℓ fun d => by
    rw [hℓ, hℓ]
    rcases (Γ.edge_eq_iff _ _).1 (b.2.1 (Γ.edge d)) with h | h
    · exact congrArg lam h.symm
    · exact (hflip _).symm.trans (congrArg lam h.symm)
  have hlab : ∀ d, T.dartLabel Γ c' (b.1 (Γ.edge d)) = lam d := fun d =>
    (congrFun (congrArg Prod.fst (hc' (Γ.vert d))) ⟨d, rfl⟩).trans (hℓ d)
  have hin : ∀ d, Γ.vert d ∈ C.vertices → Γ.edge d ≠ Γ.edge C.stop.1 →
      (∀ x ∈ C.inner, x.2.1 = false → Γ.edge x.1 ≠ Γ.edge d) →
      lam d = startLabels C b c ψ (Γ.edge d) := fun d h h' hA => by
    have hne : d ≠ Γ.flip C.stop.1 := fun e => h' (e ▸ Γ.edge_flip_apply _)
    simp only [lam, dif_pos h]
    exact (hstate ⟨_, h⟩ d rfl hne).trans
      (hU.old ⟨_, h⟩ d rfl fun ⟨x, hx, hx0, he⟩ => hA x hx hx0 he)
  refine ⟨c', ⟨fun e he => ?_, fun v hv => ?_⟩, fun w => ?_, ?_, ?_⟩
  · obtain ⟨d, rfl⟩ := Γ.edge_surjective e
    have hd : ∀ d', Γ.edge d' = Γ.edge d → Γ.vert d' ∈ C.vertices →
        lam d' = T.dartLabel Γ c (b.1 (Γ.edge d)) := fun d' hd' h => by
      rw [hin d' h (hd' ▸ (he C.stop (by simp) C.ends_mid.2).symm)
        (fun x hx hx0 => hd' ▸ he x (by simp [hx]) hx0), startLabels, hd',
        Function.update_of_ne (he C.start (by simp) C.ends_mid.1).symm]
    rw [hlab]
    by_cases h₁ : Γ.vert d ∈ C.vertices
    · exact hd d rfl h₁
    by_cases h₂ : Γ.vert (Γ.flip d) ∈ C.vertices
    · exact (hflip d).symm.trans (hd _ (Γ.edge_flip_apply d) h₂)
    · simp only [lam, dif_neg h₁, dif_neg h₂]
  · have h := congrArg Prod.snd (hc' v)
    simp only [localConfig, ℓ, dif_neg hv] at h
    exact h
  · rw [hc']
    simp only [ℓ, dif_pos w.2]
  · rw [hlab, hin _ (vert_mem_vertices List.mem_cons_self)
      (honce.1 _ (by simp) C.ends_mid.1 C.ends_mid.2)
      fun x hx hx0 => (honce.1 x (by simp [hx]) C.ends_mid.1 hx0).symm, startLabels,
      Function.update_self]
  · obtain ⟨x, hx, hv⟩ := C.exists_vert_flip_eq (y := C.stop) (by simp) C.ends_mid.2
    have h : Γ.vert (Γ.flip C.stop.1) ∈ C.vertices := hv ▸ vert_mem_vertices hx
    rw [hlab, ← hflip]
    simp only [lam, dif_pos h]
    exact (hU.fits ⟨_, h⟩ rfl).2.symm.trans (labels_flip C.stop.1 _ U.2).2.1

/-- At the end of an open path the junction shows the string and the old label of the edge. -/
theorem labels_stop (hC : C.stop ≠ C.start) {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    {X : C.vertices → Σ a b c, T.V a b c}
    (hX : ∀ w : C.vertices, localConfig Γ b.1 c w = stateConfig Γ b.1 w (X w))
    {U : (C.vertices → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)} {ψ : Σ a b c, T.V a b c}
    (h : C.transferMatrix T B b s U (X, ψ) ≠ 0) :
    T.stringLabel Γ b (C.stop.1, K.sideOfEnd b C.stop) U.2 = s ∧
      T.innerLabel Γ b (C.stop.1, K.sideOfEnd b C.stop) U.2 =
        T.dartLabel Γ c (b.1 (Γ.edge C.stop.1)) := by
  have hU := (isLaid_stop hC hX (fits_start hC h)).2 U h
  have honce := List.pairwise_cons.1 (pairwise_edge_ne hC)
  obtain ⟨x, hx, hv⟩ := C.exists_vert_flip_eq (y := C.stop) (by simp) C.ends_mid.2
  have hw : Γ.vert (Γ.flip C.stop.1) ∈ C.vertices := hv ▸ vert_mem_vertices hx
  obtain ⟨h₁, -, h₃⟩ := labels_flip (b := b) C.stop.1 (K.sideOfEnd b C.stop) U.2
  refine ⟨h₁.symm.trans (hU.fits ⟨_, hw⟩ rfl).1, h₃.symm.trans ?_⟩
  have h := hU.old ⟨_, hw⟩ _ rfl fun ⟨x, hx, hx0, he⟩ =>
    (List.pairwise_append.1 honce.2).2.2 x hx C.stop (by simp) hx0 C.ends_mid.2
      (he.trans (Γ.edge_flip_apply _))
  rwa [frameLabel, if_pos rfl, startLabels, Γ.edge_flip_apply, Function.update_of_ne
    (honce.1 C.stop (by simp) C.ends_mid.1 C.ends_mid.2).symm] at h

variable (T b) in
omit [DecidableEq V] [DecidableEq E] in
/-- There is one junction of the string `s` on an empty edge, and for a string other than the
vacuum the edge is not empty behind it. -/
theorem exists_junction {x : Γ.SidePoint K.mid K.corner} (hx : x.2.1 = false) (s : M) :
    ∃ ψ : Σ a b c, T.V a b c,
      (∀ ψ' : Σ a b c, T.V a b c, T.stringLabel Γ b (x.1, K.sideOfEnd b x) ψ' = s →
        T.innerLabel Γ b (x.1, K.sideOfEnd b x) ψ' = T.one → ψ' = ψ) ∧
      T.stringLabel Γ b (x.1, K.sideOfEnd b x) ψ = s ∧
      T.innerLabel Γ b (x.1, K.sideOfEnd b x) ψ = T.one ∧
      (s ≠ T.one → T.outerLabel Γ b (x.1, K.sideOfEnd b x) ψ ≠ T.one) := by
  by_cases ho : b.1 (Γ.edge x.1) = x.1
  · simp only [sideOfEnd, stringLabel, innerLabel, outerLabel, hx, ho, decide_true, Bool.or_true,
      if_true]
    refine ⟨⟨s, T.dual s, T.one, T.cup s⟩, ?_, rfl, rfl, fun hs h => hs ?_⟩
    · rintro ⟨a, c, u, ψ⟩ ha hu
      obtain rfl : a = s := ha
      obtain rfl : u = T.one := hu
      obtain rfl := T.eq_dual_of_V_one ψ
      have := T.subsingleton_V_one a (T.dual a)
      rw [Subsingleton.elim ψ]
    · rw [← T.dual_dual s, show T.dual s = T.one from h]
      exact (T.eq_dual_of_V_one (T.unitL T.one)).symm
  · simp only [sideOfEnd, stringLabel, innerLabel, outerLabel, hx, ho, decide_false, Bool.or_false,
      if_true, if_false, Bool.false_eq_true]
    refine ⟨⟨s, T.one, s, T.unitL s⟩, ?_, rfl, rfl, fun hs h => hs h⟩
    rintro ⟨a, c, u, ψ⟩ ha hc
    obtain rfl : a = s := ha
    obtain rfl : c = T.one := hc
    obtain rfl := T.vacuum_right _ _ ψ
    rw [T.unitL_unique _ ψ]

variable [Fintype V] [Fintype E]

variable (C T B b s) in
/-- The string operator `endOp` for junctions with any labels. It vanishes unless they have the
label of the string. -/
noncomputable def layOp (ψ' ψ : Σ a b c, T.V a b c) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun c' c =>
      if (∀ e, (∀ x ∈ C.stop :: C.start :: C.inner, x.2.1 = false → Γ.edge x.1 ≠ e) →
            T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e)) ∧
          ∀ v, v ∉ C.vertices → c' (Sum.inr v) = c (Sum.inr v) then
        ∑ X' : C.vertices → Σ a b c, T.V a b c, ∑ X : C.vertices → Σ a b c, T.V a b c,
          if ∀ (w : C.vertices) (r : D), Γ.vert r = w → Γ.IsRoot b.1 r →
              T.IsStateAt Γ b.1 c' r (X' w) ∧ T.IsStateAt Γ b.1 c r (X w) then
            C.transferMatrix T B b s (X', ψ') (X, ψ)
          else 0
      else 0)

/-- The amplitudes of a state on which a string with given junctions at its ends acts. -/
theorem layOp_apply (ψ' ψ : Σ a b c, T.V a b c)
    (Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) (c' : (x : E ⊕ V) → T.SiteBasis Γ x) :
    C.layOp T B b s ψ' ψ Ω c' = ∑ c, ∑ X', ∑ X,
      open scoped Classical in
      if C.AgreeOff b c' c ∧
          (∀ w : C.vertices, localConfig Γ b.1 c' w = stateConfig Γ b.1 w (X' w)) ∧
          ∀ w : C.vertices, localConfig Γ b.1 c w = stateConfig Γ b.1 w (X w) then
        C.transferMatrix T B b s (X', ψ') (X, ψ) * Ω c
      else 0 := by
  classical
  rw [layOp, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.of_apply]
  by_cases h : C.AgreeOff b c' c
  · refine (congrArg (· * Ω c) (if_pos h)).trans ?_
    simp only [h, true_and, forall_isStateAt_iff, Finset.sum_mul, ite_mul, zero_mul]
  · refine (congrArg (· * Ω c) (if_neg h)).trans ?_
    simp [h]

end FurtherNotions.BoundaryStrings.StringPath
