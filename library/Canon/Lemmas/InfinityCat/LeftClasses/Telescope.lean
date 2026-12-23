import Canon.Lemmas.InfinityCat.ColimitSkeleta.Union
import Canon.Lemmas.InfinityCat.LeftClasses.Basic

/-!
# Cocones on the telescope of an increasing sequence

Let `F` be an increasing sequence of shapes with union `L` and let a shape `T` receive the stages
and their cylinders, each cylinder joining a stage to the next one, compatibly with a map `T ⟶ L`.
Two cocones on a diagram on `L` whose restrictions to `T` are joined over the identity are joined
over the identity: on each stage the two ends of a cylinder give homotopic edges, and a sequence
of edges compatible up to homotopy is homotopic to a compatible one, which glues.

## Main results

* `InfinityCat.LeftClass.edgeClass_eq_of_trivialFibration`: parallel edges over one edge.
* `InfinityCat.LeftClass.exists_lift_edgeClass`: lifting an edge in its class.
* `InfinityCat.LeftClass.exists_edge_of_telescope`: the statement.
-/

universe u

open CategoryTheory Simplicial Opposite SSet Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.LeftClass

open altSlice

/-- Parallel edges of a quasicategory with one image under a trivial fibration have one class. -/
theorem edgeClass_eq_of_trivialFibration {X Y : SSet.{u}} {φ : X ⟶ Y}
    (hφ : trivialFibrations φ) {a b : X _⦋0⦌} (x y : Edge a b)
    (h : φ.app _ x.edge = φ.app _ y.edge) : edgeClass x = edgeClass y := by
  obtain ⟨σ, hσ⟩ := boundary.exists_desc (X := X) (n := 0)
    ![SSet.yonedaEquiv.symm (Edge.id b).edge, SSet.yonedaEquiv.symm y.edge,
      SSet.yonedaEquiv.symm x.edge] (by
    intro j k hjk
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp]
    fin_cases j <;> fin_cases k <;> first | (exact absurd hjk (by decide)) | simp [-Edge.id_edge])
  let c := Edge.CompStruct.compId (x.map φ)
  have : HasLiftingProperty ∂Δ[2].ι φ := hφ _ (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq σ ∂Δ[2].ι φ (SSet.yonedaEquiv.symm c.simplex) := ⟨boundary.hom_ext fun i => by
    rw [boundary.ι_ι_assoc, ← Category.assoc, hσ]
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply, yonedaEquiv_comp]
    fin_cases i <;> dsimp <;> rw [Equiv.apply_symm_apply]
    · refine Eq.trans ?_ c.d₀.symm
      exact congrArg (·.edge) (Edge.map_id b φ)
    · exact h.symm.trans c.d₁.symm
    · exact c.d₂.symm⟩
  have face : ∀ i, X.δ i (yonedaEquiv sq.lift) = yonedaEquiv (boundary.ι i ≫ σ) :=
    (boundary_ι_comp_eq_iff σ sq.lift).1 sq.fac_left
  obtain ⟨s⟩ : Nonempty (Edge.CompStruct x (Edge.id b) y) :=
    ⟨Edge.CompStruct.mk (yonedaEquiv sq.lift)
      ((face 2).trans (by rw [hσ]; exact SSet.yonedaEquiv.apply_symm_apply _))
      ((face 0).trans (by rw [hσ]; exact SSet.yonedaEquiv.apply_symm_apply _))
      ((face 1).trans (by rw [hσ]; exact SSet.yonedaEquiv.apply_symm_apply _))⟩
  exact ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
    (Truncated.HomotopyCategory.homMk_id _).symm)).trans
      (Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated)

/-- Equal composites have equal values. -/
theorem app_app_comp_eq {X Y Y' Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z}
    (e : f ≫ g = f' ≫ g') {n : SimplexCategoryᵒᵖ} (x : X.obj n) :
    g.app n (f.app n x) = g'.app n (f'.app n x) :=
  congrArg (fun φ : X ⟶ Z => φ.app n x) e

/-- The image of an edge, as an edge between given vertices. -/
theorem exists_edge_eq_app {X Y : SSet.{u}} (f : X ⟶ Y) {a b : X _⦋0⦌} (d : Edge a b)
    {a' b' : Y _⦋0⦌} (ha : f.app _ a = a') (hb : f.app _ b = b') :
    ∃ d' : Edge a' b', d'.edge = f.app _ d.edge := by
  subst ha hb
  exact ⟨d.map f, rfl⟩

variable {C : SSet.{u}} [Quasicategory C]

/-- Along a left fibration an edge moves within its class to a lift of a given edge of the class
of its image. -/
theorem exists_lift_edgeClass {T S : SSet.{u}} [Quasicategory T] [Quasicategory S] {r : T ⟶ S}
    (hr : leftFibrations r) {a b : T _⦋0⦌} (d : Edge a b) (e : Edge (r.app _ a) (r.app _ b))
    (h : edgeClass e = edgeClass (d.map r)) :
    ∃ e' : Edge a b, r.app _ e'.edge = e.edge ∧ edgeClass e' = edgeClass d := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (Edge.id (r.app _ a)) e (d.map r)).2
    ((congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id _)).trans
      ((Category.id_comp _).trans h))
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hr.exists_triangle (Edge.id a).edge d.edge s.simplex
    ((Edge.id a).src_eq.trans d.src_eq.symm)
    (s.d₂.trans (congrArg (·.edge) (Edge.map_id a r)).symm) s.d₁
  let e' : Edge a b := Edge.mk (T.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (T.δ 0) hτ₂).trans (Edge.id a).tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (T.δ 0) hτ₁).trans d.tgt_eq))
  refine ⟨e', ((δ_naturality_apply r 0 τ).trans (congrArg (S.δ 0) hτ)).trans s.d₀, ?_⟩
  have := (TwoCells.nonempty_compStruct_iff (Edge.id a) e' d).1
    ⟨Edge.CompStruct.mk τ hτ₂ rfl hτ₁⟩
  exact ((Category.id_comp _).symm.trans
    (congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id _).symm)).trans this

/-- The two ends of an edge of cocones on a cylinder between pulled back cocones have one
class. -/
theorem edgeClass_eq_of_cylinder {K : SSet.{u}} (qK : K ⟶ C) {u v : (altSlice qK) _⦋0⦌}
    (h₀ : SSet.ι₀ ≫ fst K Δ[1] ≫ qK = qK) (h₁ : SSet.ι₁ ≫ fst K Δ[1] ≫ qK = qK)
    (x : Edge ((restrictTo (fst K Δ[1]) (rfl : fst K Δ[1] ≫ qK = _)).app _ u)
      ((restrictTo (fst K Δ[1]) (rfl : fst K Δ[1] ≫ qK = _)).app _ v))
    (d₀ d₁ : Edge u v) (hd₀ : (restrictTo SSet.ι₀ h₀).app _ x.edge = d₀.edge)
    (hd₁ : (restrictTo SSet.ι₁ h₁).app _ x.edge = d₁.edge) : edgeClass d₀ = edgeClass d₁ := by
  have := altSlice.quasicategory qK
  have := altSlice.quasicategory (fst K Δ[1] ≫ qK)
  have hlast : (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) = CartesianMonoidalCategory.lift (𝟙 K)
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last 1))) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [SSet.ι₁_fst, lift_fst]
    · rw [SSet.ι₁_snd, lift_snd]
      rfl
  have htriv : trivialFibrations (restrictTo SSet.ι₁ h₁) := by
    have e : restrictTo SSet.ι₁ h₁ = restrictTo _ (hlast ▸ h₁) := restrictTo_congr hlast h₁
    rw [e]
    unfold restrictTo
    exact MorphismProperty.comp_mem (W := (MorphismProperty.monomorphisms SSet.{u}).rlp) _ _
      (trivialFibrations_restrict_lastVertices K 1 _) fun _ _ _ _ => inferInstance
  have hsect : ∀ {i : K ⟶ K ⊗ Δ[1]} (hi : i ≫ fst K Δ[1] ≫ qK = qK), i ≫ fst _ _ = 𝟙 K →
      ∀ {n} (t : (altSlice qK) _⦋n⦌), (restrictTo i hi).app _
        ((restrictTo (fst K Δ[1]) (rfl : fst K Δ[1] ≫ qK = _)).app _ t) = t :=
    fun {i} hi e {_} t => congrArg (fun φ : altSlice qK ⟶ altSlice qK => φ.app _ t)
      ((restrictTo_comp (fst K Δ[1]) i rfl hi).trans (restrictTo_eq_id e _))
  let y := d₁.map (restrictTo (fst K Δ[1]) (rfl : fst K Δ[1] ≫ qK = _))
  have hxy : edgeClass x = edgeClass y :=
    edgeClass_eq_of_trivialFibration htriv x y
      (hd₁.trans (hsect h₁ (SSet.ι₁_fst _) _).symm)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff x (Edge.id _) y).2
    ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
      ((Category.comp_id _).trans hxy))
  let s' := s.map (restrictTo SSet.ι₀ h₀)
  obtain ⟨s''⟩ : Nonempty (Edge.CompStruct d₀ (Edge.id v) d₁) :=
    ⟨Edge.CompStruct.mk s'.simplex (s'.d₂.trans hd₀)
      (s'.d₀.trans (by
        rw [Edge.map_id]
        exact congrArg (fun t => (Edge.id t).edge) (hsect h₀ (SSet.ι₀_fst _) v)))
      (s'.d₁.trans (hsect h₀ (SSet.ι₀_fst _) _))⟩
  exact ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
    (Truncated.HomotopyCategory.homMk_id _).symm)).trans
      (Truncated.HomotopyCategory.homMk_comp_homMk s''.toTruncated)

/-- Classes of edges whose ends have been renamed. -/
private theorem edgeClass_ofEq {X : SSet.{u}} [Quasicategory X] {a b a' b' : X _⦋0⦌} (ha : a = a')
    (hb : b = b') {e : Edge a b} {f : Edge a' b'}
    (h : edgeClass e = edgeClass (f.ofEq ha.symm hb.symm)) :
    edgeClass (e.ofEq ha hb) = edgeClass f := by
  subst ha hb
  exact h

/-- Edges in a tower of left fibrations that are compatible up to homotopy can be replaced by
compatible ones, and the first of them stays. -/
private theorem exists_compatible_edges {L : ℕ → SSet.{u}} (hL : ∀ n, Quasicategory (L n))
    {r : ∀ n, L (n + 1) ⟶ L n} (hr : ∀ n, leftFibrations (r n)) {x x' : ∀ n, (L n) _⦋0⦌}
    (hx : ∀ n, (r n).app _ (x (n + 1)) = x n) (hx' : ∀ n, (r n).app _ (x' (n + 1)) = x' n)
    (d : ∀ n, Edge (x n) (x' n))
    (hd : ∀ n (d' : Edge (x n) (x' n)), d'.edge = (r n).app _ (d (n + 1)).edge →
      edgeClass (d n) = edgeClass d') :
    ∃ e : ∀ n, Edge (x n) (x' n), e 0 = d 0 ∧
      ∀ n, (r n).app _ (e (n + 1)).edge = (e n).edge := by
  let S : ∀ n, Type u := fun n => {e : Edge (x n) (x' n) // edgeClass e = edgeClass (d n)}
  have step : ∀ n (e : S n), ∃ e' : S (n + 1), (r n).app _ e'.1.edge = e.1.edge := fun n e => by
    obtain ⟨e', he', hcls⟩ := exists_lift_edgeClass (hr n) (d (n + 1))
      (e.1.ofEq (hx n).symm (hx' n).symm) (edgeClass_ofEq _ _ (e.2.trans (hd n _ rfl)))
    exact ⟨⟨e', hcls⟩, he'⟩
  choose next hnext using step
  let e : ∀ n, S n := fun n => Nat.rec (motive := fun n => S n) ⟨d 0, rfl⟩ (fun n e => next n e) n
  exact ⟨fun n => (e n).1, rfl, fun n => hnext n (e n)⟩

/-- Members of a tower that correspond to one another have one value under compatible maps. -/
private theorem app_eq_of_tower {L : ℕ → SSet.{u}} {Y : SSet.{u}} {r : ∀ n, L (n + 1) ⟶ L n}
    {f : ∀ n, L n ⟶ Y} (hf : ∀ n, r n ≫ f n = f (n + 1)) {d : SimplexCategoryᵒᵖ}
    {x : ∀ n, (L n).obj d} (hx : ∀ n, (r n).app _ (x (n + 1)) = x n) {y : Y.obj d}
    (h₀ : (f 0).app _ (x 0) = y) (n : ℕ) : (f n).app _ (x n) = y := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    exact (congrArg (fun φ : L (n + 1) ⟶ Y => φ.app _ (x (n + 1))) (hf n).symm).trans
      ((congrArg ((f n).app _) (hx n)).trans ih)

/-- If vertices are known by their images, an edge with the right images has the right ends. -/
private theorem exists_edge_of_images {A Y : SSet.{u}} {L : ℕ → SSet.{u}} {p : A ⟶ Y}
    {R : ∀ n, A ⟶ L n}
    (hA : ∀ a b : (Δ[0] : SSet.{u}) ⟶ A, a ≫ p = b ≫ p → (∀ n, a ≫ R n = b ≫ R n) → a = b)
    {τ τ' : A _⦋0⦌} {z : Y _⦋0⦌} (hτ : p.app _ τ = z) (hτ' : p.app _ τ' = z)
    (e : ∀ n, Edge ((R n).app _ τ) ((R n).app _ τ')) {G : (Δ[1] : SSet.{u}) ⟶ A}
    (hp : G ≫ p = SSet.yonedaEquiv.symm (Edge.id z).edge)
    (hG : ∀ n, G ≫ R n = SSet.yonedaEquiv.symm (e n).edge) :
    ∃ e : Edge τ τ', p.app _ e.edge = (Edge.id z).edge := by
  have hG' : ∀ {X : SSet.{u}} (f : A ⟶ X) {x : X _⦋1⦌}, G ≫ f = SSet.yonedaEquiv.symm x →
      f.app _ (SSet.yonedaEquiv G) = x := fun f x h => by
    rw [← SSet.yonedaEquiv_comp, h, Equiv.apply_symm_apply]
  have hend : ∀ (i : Fin 2) (t : A _⦋0⦌), Y.δ i (Edge.id z).edge = p.app _ t →
      (∀ n, (L n).δ i (e n).edge = (R n).app _ t) → A.δ i (SSet.yonedaEquiv G) = t :=
    fun i t ht he => by
      refine SSet.yonedaEquiv.symm.injective (hA _ _ ?_ fun n => ?_)
      · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, δ_naturality_apply, hG' p hp, ht]
      · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, δ_naturality_apply, hG' _ (hG n), he]
  exact ⟨Edge.mk (SSet.yonedaEquiv G)
    (hend 1 τ ((Edge.id z).src_eq.trans hτ.symm) fun n => (e n).src_eq)
    (hend 0 τ' ((Edge.id z).tgt_eq.trans hτ'.symm) fun n => (e n).tgt_eq), hG' p hp⟩

variable {F : ℕ ⥤ SSet.{u}} {cF : Cocone F} (hF : IsColimit cF)

include hF in
/-- Edges of cocones on the stages that are compatible up to homotopy come from one edge of
cocones on the union. -/
theorem exists_edge_of_stages (hmono : ∀ n : ℕ, Mono (F.map (homOfLE n.le_succ)))
    (q : cF.pt ⟶ C) {τ τ' : (altSlice q) _⦋0⦌} {z : C _⦋0⦌}
    (hτ : (forget q).app _ τ = z) (hτ' : (forget q).app _ τ' = z)
    (d : ∀ n, Edge ((restrictTo (cF.ι.app n) (rfl : cF.ι.app n ≫ q = _)).app _ τ)
      ((restrictTo (cF.ι.app n) (rfl : cF.ι.app n ≫ q = _)).app _ τ'))
    (hd₀ : (forget (cF.ι.app 0 ≫ q)).app _ (d 0).edge = (Edge.id z).edge)
    (hd : ∀ n (d' : Edge ((restrictTo (cF.ι.app n) (rfl : cF.ι.app n ≫ q = _)).app _ τ)
        ((restrictTo (cF.ι.app n) (rfl : cF.ι.app n ≫ q = _)).app _ τ')),
      d'.edge = (restrictTo (F.map (homOfLE n.le_succ)) (cF.w_assoc _ q)).app _ (d (n + 1)).edge →
        edgeClass (d n) = edgeClass d') :
    ∃ e : Edge τ τ', (forget q).app _ e.edge = (Edge.id z).edge := by
  let L : ℕ → SSet.{u} := fun n => altSlice (cF.ι.app n ≫ q)
  have hL : ∀ n, Quasicategory (L n) := fun n => altSlice.quasicategory _
  let r : ∀ n, L (n + 1) ⟶ L n := fun n =>
    restrictTo (F.map (homOfLE n.le_succ)) (cF.w_assoc _ q)
  let R : ∀ n, altSlice q ⟶ L n := fun n => restrictTo (cF.ι.app n) rfl
  have hR : ∀ n, R (n + 1) ≫ r n = R n := fun n =>
    (restrictTo_comp _ _ _ _).trans (restrictTo_congr (cF.w _) _)
  have hr : ∀ n, leftFibrations (r n) := fun n =>
    have := hmono n
    leftFibrations_restrictTo _ _
  obtain ⟨e, he₀, he⟩ := exists_compatible_edges hL hr (fun n => app_map _ (hR n) τ)
    (fun n => app_map _ (hR n) τ') d hd
  -- gluing
  let g : ∀ n, (Δ[1] : SSet.{u}) ⟶ L n := fun n => SSet.yonedaEquiv.symm (e n).edge
  have hg : ∀ n, g (n + 1) ≫ r n = g n := fun n =>
    (yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm (he n))
  have hmap : ∀ i k, g (i + k) ≫
      restrictTo (F.map (homOfLE (i.le_add_right k))) (cF.w_assoc _ q) = g i := fun i k => by
    induction k with
    | zero => exact (congrArg _ (restrictTo_eq_id (F.map_id i) _)).trans (Category.comp_id _)
    | succ k ih =>
      refine Eq.trans ?_ ih
      conv_rhs => rw [← hg (i + k)]
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine congrArg _ (Eq.symm (restrictTo_comp_eq _ _ ?_ _ _))
      rw [← F.map_comp]
      rfl
  have hv₀ : ∀ n, (forget (cF.ι.app n ≫ q)).app _ (e n).edge = (Edge.id z).edge :=
    app_eq_of_tower (L := L) (r := r) (f := fun n => forget (cF.ι.app n ≫ q))
      (fun n => restrictTo_forget _ _) he (by rwa [he₀])
  obtain ⟨G, hGv, hG⟩ := altSlice.exists_glue hF q (SSet.yonedaEquiv.symm (Edge.id z).edge) g
    (fun n => (yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm (hv₀ n)))
    (fun i j f => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
      exact hmap i k)
  exact exists_edge_of_images (fun _ _ => altSlice.glue_ext hF q _ _) hτ hτ' e hGv hG

include hF in
/-- **The telescope.**  Two cocones with one vertex whose restrictions to the telescope are
joined over the identity are joined over the identity. -/
theorem exists_edge_of_telescope (hmono : ∀ n : ℕ, Mono (F.map (homOfLE n.le_succ)))
    (q : cF.pt ⟶ C) {T : SSet.{u}} (P : T ⟶ cF.pt) (a : ∀ n, F.obj n ⟶ T)
    (b : ∀ n, F.obj n ⊗ Δ[1] ⟶ T) (ha : ∀ n, a n ≫ P = cF.ι.app n)
    (hb : ∀ n, b n ≫ P = fst _ _ ≫ cF.ι.app n) (hb₀ : ∀ n, SSet.ι₀ ≫ b n = a n)
    (hb₁ : ∀ n, SSet.ι₁ ≫ b n = F.map (homOfLE n.le_succ) ≫ a (n + 1))
    {τ τ' : (altSlice q) _⦋0⦌} {z : C _⦋0⦌}
    (hτ : (forget q).app _ τ = z) (hτ' : (forget q).app _ τ' = z)
    (D : Edge ((restrictTo P (rfl : P ≫ q = _)).app _ τ)
      ((restrictTo P (rfl : P ≫ q = _)).app _ τ'))
    (hD : (forget (P ≫ q)).app _ D.edge = (Edge.id z).edge) :
    ∃ e : Edge τ τ', (forget q).app _ e.edge = (Edge.id z).edge := by
  have haq : ∀ n, a n ≫ P ≫ q = cF.ι.app n ≫ q := fun n => by rw [reassoc_of% (ha n)]
  have hA : ∀ n, restrictTo P (rfl : P ≫ q = _) ≫ restrictTo (a n) (haq n) =
      restrictTo (cF.ι.app n) rfl := fun n =>
    (restrictTo_comp _ _ _ _).trans (restrictTo_congr (ha n) _)
  choose d hd using fun n => exists_edge_eq_app (restrictTo (a n) (haq n)) D (app_map _ (hA n) τ)
    (app_map _ (hA n) τ')
  refine exists_edge_of_stages hF hmono q hτ hτ' d ?_ fun n d' hd' => ?_
  · rw [hd, ← hD]
    exact (NatTrans.comp_app_apply _ _ _ _).symm.trans
      (congrArg (fun φ : altSlice (P ≫ q) ⟶ C => φ.app _ D.edge) (restrictTo_forget _ _))
  have hbq : b n ≫ P ≫ q = fst _ _ ≫ cF.ι.app n ≫ q := by rw [reassoc_of% (hb n)]
  have hB : restrictTo P (rfl : P ≫ q = _) ≫ restrictTo (b n) hbq =
      restrictTo (cF.ι.app n) rfl ≫ restrictTo (fst _ _) rfl :=
    (restrictTo_comp _ _ _ _).trans
      ((restrictTo_congr (hb n) _).trans (restrictTo_comp _ _ _ _).symm)
  have h₀ : SSet.ι₀ ≫ fst (F.obj n) Δ[1] ≫ cF.ι.app n ≫ q = cF.ι.app n ≫ q := by
    rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp]
  have h₁ : SSet.ι₁ ≫ fst (F.obj n) Δ[1] ≫ cF.ι.app n ≫ q = cF.ι.app n ≫ q := by
    rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp]
  obtain ⟨x, hx⟩ := exists_edge_eq_app (restrictTo (b n) hbq) D (app_app_comp_eq hB τ)
    (app_app_comp_eq hB τ')
  refine edgeClass_eq_of_cylinder (cF.ι.app n ≫ q) h₀ h₁ x _ _ ?_ ?_
  · rw [hx, hd]
    exact (NatTrans.comp_app_apply _ _ _ _).symm.trans
      (congrArg (fun φ : altSlice (P ≫ q) ⟶ _ => φ.app _ D.edge)
        ((restrictTo_comp (b n) SSet.ι₀ hbq h₀).trans (restrictTo_congr (hb₀ n) _)))
  · rw [hx, hd', hd]
    exact app_app_comp_eq ((restrictTo_comp (b n) SSet.ι₁ hbq h₁).trans
      ((restrictTo_congr (hb₁ n) _).trans
        (restrictTo_comp (a (n + 1)) _ (haq (n + 1)) (cF.w_assoc _ q)).symm)) D.edge

end InfinityCat.LeftClass
