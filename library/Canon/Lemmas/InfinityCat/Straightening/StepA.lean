import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.LeftStraighten.StepA
import Canon.Lemmas.InfinityCat.Straightening.Systems

/-!
# Forgetting coCartesian systems is a trivial fibration

Compatible coCartesian systems on the faces of a coCartesian family over `S × Δ[n + 1]` give
transports on the box of chains out of `0`, which is `∂ × Δ[1] ∪ cube × {0}`; one relative
transport with coCartesian components fills the cube.  The transport obtained preserves coCartesian
edges, as every chain of two subsets is reached from `{0}` by triangles of such edges.

## Main results

* `InfinityCat.Straightening.exists_system_preserves`: the extension.
* `InfinityCat.Straightening.trivialFibrations_coCartesianSystemsToFunctors`: the trivial
  fibration.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.Straightening

open LeftStraighten

variable {S : SSet.{u}} {n : ℕ}

/-- A chain of three subsets out of `0`. -/
def threeChain {a b c : Finset (Fin (n + 1))} (hab : a ⊆ b) (hbc : b ⊆ c) (h₀ : 0 ∈ a) :
    (out.{u} (0 : Fin (n + 1))).obj (op ⦋2⦌) :=
  out.mk ![a, b, c] (Fin.monotone_iff_le_succ.2 fun i => by fin_cases i <;> assumption)
    (fun j => by fin_cases j <;> [exact h₀; exact hab h₀; exact hbc (hab h₀)])
    fun _ _ _ => Fin.zero_le _

/-- A chain of two subsets out of `0`. -/
def twoChain {a b : Finset (Fin (n + 1))} (hab : a ⊆ b) (h₀ : 0 ∈ a) :
    (out.{u} (0 : Fin (n + 1))).obj (op ⦋1⦌) :=
  out.mk ![a, b] (Fin.monotone_iff_le_succ.2 fun i => by fin_cases i; exact hab)
    (fun j => by fin_cases j <;> [exact h₀; exact hab h₀])
    fun _ _ _ => Fin.zero_le _

/-- The transports on proper chains preserve coCartesian edges. -/
def PartialPreserves {e : Family (S ⊗ Δ[n + 1])} {X : Fin (n + 2) → Over S}
    (p : PartialSystem (𝟙 (S ⊗ Δ[n + 1])) e X) : Prop :=
  ∀ (i : Fin (n + 2)) (x : (X i).left _⦋1⦌) (I : (out.{u} i).obj (op ⦋1⦌))
    (hI : I ∈ (out.proper i).obj (op ⦋1⦌)),
    IsCoCartesianEdge (X i).hom x → IsCoCartesianEdge e.proj (p.app i x I hI)

/-- The chain out of `0` of a trace and the membership of the last vertex. -/
noncomputable def ofTrace (n : ℕ) :
    subsetCube.{u} n ⊗ Δ[1] ⟶ out.{u} (0 : Fin (n + 2)) :=
  (subsetCube.succIso n).inv ≫ out.ofCube (n + 1)

/-- The trace and the membership of the last vertex of a chain out of `0`. -/
noncomputable def toTrace (n : ℕ) :
    out.{u} (0 : Fin (n + 2)) ⟶ subsetCube.{u} n ⊗ Δ[1] :=
  out.toCube (n + 1) ≫ (subsetCube.succIso n).hom

@[reassoc]
theorem toTrace_ofTrace (n : ℕ) : toTrace.{u} n ≫ ofTrace n = 𝟙 _ := by
  rw [toTrace, ofTrace, Category.assoc, Iso.hom_inv_id_assoc]
  exact (out.cubeIso (n + 1)).hom_inv_id

@[reassoc]
theorem ofTrace_toTrace (n : ℕ) : ofTrace.{u} n ≫ toTrace n = 𝟙 _ := by
  rw [toTrace, ofTrace, Category.assoc]
  erw [(out.cubeIso (n + 1)).inv_hom_id_assoc]
  exact (subsetCube.succIso n).inv_hom_id

/-- Which traces give chains in the box. -/
theorem ofTrace_mem_box_iff {d : SimplexCategoryᵒᵖ}
    (z : (subsetCube.{u} n ⊗ Δ[1]).obj d) :
    (ofTrace n).app d z ∈ (out.box n).obj d ↔
      (stdSimplex.objEquiv z.2).toOrderHom (Fin.last _) = 0 ∨
        z.1 ∈ (subsetCube.boundary n).obj d := by
  rw [← out.toCube_mem_boxZero_iff, subsetCube.boxZero_eq_preimage]
  change (toTrace n).app d ((ofTrace n).app d z) ∈
    ((subsetCube.boundary n).unionProd Λ[1, 0]).obj d ↔ _
  rw [show (toTrace n).app d ((ofTrace n).app d z) = z from
    congrArg (fun φ : subsetCube.{u} n ⊗ Δ[1] ⟶ subsetCube.{u} n ⊗ Δ[1] => φ.app d z)
      (ofTrace_toTrace n)]
  refine (Subcomplex.mem_unionProd_iff _ _ z).trans ?_
  rw [subsetCube.mem_horn_one_zero_iff]

/-- The trace of the chain that adds the last vertex. -/
theorem toTrace_twoChain (n : ℕ) :
    (toTrace.{u} n).app (op ⦋1⦌)
        (twoChain.{u} (Finset.subset_univ (Finset.univ.erase (Fin.last (n + 1))))
          (Finset.mem_erase.2 ⟨(Fin.last_pos).ne, Finset.mem_univ _⟩)) =
      ((subsetCube.{u} n).σ 0 (subsetCube.mk (fun _ => Finset.univ) fun _ _ _ => subset_rfl),
        SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := by
  generalize hT : twoChain.{u} (Finset.subset_univ (Finset.univ.erase (Fin.last (n + 1))))
    (Finset.mem_erase.2 ⟨(Fin.last_pos).ne, Finset.mem_univ _⟩) = T
  have h₀ : ∀ k, k ∈ out.mem T 0 ↔ k ≠ Fin.last (n + 1) := fun k => by
    rw [← hT]
    exact ⟨fun h => (Finset.mem_erase.1 h).1,
      fun h => Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩⟩
  have h₁ : ∀ k, k ∈ out.mem T 1 := fun k => by
    rw [← hT]
    exact Finset.mem_univ k
  let w : (subsetCube.{u} (n + 1)).obj (op ⦋1⦌) := (out.toCube (n + 1)).app (op ⦋1⦌) T
  refine Prod.ext ?_ ?_
  · refine subsetCube.ext fun j => Finset.eq_univ_iff_forall.2 fun l => ?_
    change l ∈ subsetCube.restrict (subsetCube.chain w j)
    refine subsetCube.mem_restrict.2 ((out.mem_toCube_iff T j l.castSucc).2 ?_)
    fin_cases j
    · exact (h₀ _).2 fun h =>
        l.castSucc_lt_last.ne (Fin.succ_inj.1 (h.trans (Fin.succ_last n).symm))
    · exact h₁ _
  · refine out.stdSimplex_ext fun j => ?_
    change subsetCube.lastBit (subsetCube.chain w j) = j
    fin_cases j
    · refine subsetCube.lastBit_eq_zero_iff.2 fun h => ?_
      exact (h₀ _).1 ((out.mem_toCube_iff T (0 : Fin 2) (Fin.last n)).1 h) (Fin.succ_last n)
    · exact subsetCube.lastBit_eq_one_iff.2
        ((out.mem_toCube_iff T (1 : Fin 2) (Fin.last n)).2 (h₁ _))

section Lift

variable {e : Family (S ⊗ Δ[n + 1])} {X : Fin (n + 2) → Over S}
  (p : PartialSystem (𝟙 (S ⊗ Δ[n + 1])) e X)

/-- The transport on the side of the box. -/
noncomputable def sideMap :
    ((X 0).left ⊗ (subsetCube.boundary.{u} n : SSet.{u})) ⊗ Δ[1] ⟶ e.total :=
  (α_ _ _ _).hom ≫ (X 0).left ◁ Subfunctor.lift ((subsetCube.boundary n).ι ▷ _ ≫ ofTrace n)
    (fun d => by
      rintro _ ⟨z, rfl⟩
      exact (ofTrace_mem_box_iff _).2 (Or.inr z.1.2)) ≫ p.boxMap

/-- The transport on the bottom of the box. -/
noncomputable def bottomMap : (X 0).left ⊗ subsetCube n ⟶ e.total :=
  (X 0).left ◁ Subfunctor.lift (ι₀ ≫ ofTrace n)
    (fun d => by
      rintro _ ⟨z, rfl⟩
      exact (ofTrace_mem_box_iff _).2 (Or.inl rfl)) ≫ p.boxMap

/-- The base of the transport on the cube. -/
noncomputable def cubeBase :
    ((X 0).left ⊗ subsetCube n) ⊗ Δ[1] ⟶ S ⊗ Δ[n + 1] :=
  (α_ _ _ _).hom ≫ ((X 0).hom ⊗ₘ (ofTrace n ≫ out.maxMap 0))

/-- A component of a homotopy, as the value on an edge. -/
theorem component_eq {K E : SSet.{u}} (g : K ⊗ Δ[1] ⟶ E) (k : K _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g) =
      g.app _ (K.σ 0 k, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := by
  rw [SSet.yonedaEquiv_comp]
  refine congrArg (g.app _) (Prod.ext ?_ rfl)
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => K.map φ.op k) (Subsingleton.elim _ _)

/-- The box value on an edge with degenerate member and constant trace is coCartesian. -/
theorem isCoCartesianEdge_boxMap (hX : ∀ i, IsCoCartesianFibration (X i).hom)
    (hp : PartialPreserves p) (v : (X 0).left _⦋0⦌)
    (I : (out.box.{u} n : SSet.{u}).obj (op ⦋1⦌))
    (htrace : ∀ k, k ≠ Fin.last (n + 1) → k ∈ out.mem I.1 1 → k ∈ out.mem I.1 0) :
    IsCoCartesianEdge e.proj (p.boxMap.app _ ((X 0).left.σ 0 v, I)) := by
  obtain ⟨I, hI⟩ := I
  obtain h | ⟨c, h₀, h₁, hc⟩ := hI
  · exact Eq.mpr
      (congrArg (IsCoCartesianEdge e.proj) (p.boxMap_eq_app ((X 0).left.σ 0 v) ⟨I, Or.inl h⟩ h))
      (hp 0 _ _ h (isCoCartesianEdge_degenerateEdge (hX 0) v))
  let B := (out.below 0 c (Fin.zero_le c)).app (op ⦋1⦌) I
  let B₀ := (out.{u} (0 : Fin (n + 2))).δ 1 B
  have hB : (out.{u} (0 : Fin (n + 2))).σ 0 B₀ = B := by
    refine out.ext fun j => ?_
    fin_cases j
    · rfl
    change out.mem B 0 = out.mem B 1
    refine (subsetCube.chain_mono B.1 (Fin.zero_le 1)).antisymm fun k hk => ?_
    change k ∈ insert c ((out.mem I 1).filter (· ≤ c)) at hk
    change k ∈ insert c ((out.mem I 0).filter (· ≤ c))
    rw [Finset.mem_insert, Finset.mem_filter] at hk ⊢
    refine hk.imp_right fun h => ⟨htrace k (fun hl => h₁ ?_) h.1, h.2⟩
    exact le_antisymm (Fin.le_last c) (hl ▸ h.2)
  have hb₀ : B₀ ∈ (out.proper 0).obj (op ⦋0⦌) :=
    (out.proper 0).map _ (out.below_mem_proper_of_ne_last (Fin.zero_le c) h₁ I)
  obtain ⟨w, hw, -⟩ := p.existsUnique c (p.app 0 v B₀ hb₀)
    ((congrArg Prod.snd (p.proj_app 0 v _ hb₀)).trans
      ((out.maxMap_eq_iff _ _).2 fun j => out.maxHom_below (Fin.zero_le c) I _))
  have hw' : p.app c ((X c).left.σ 0 w) (out.single c (op ⦋1⦌))
      (out.single_mem_proper c _) =
        p.app 0 ((X 0).left.σ 0 v) B (out.below_mem_proper_of_ne_last (Fin.zero_le c) h₁ I) := by
    refine Eq.trans ?_ ((congrArg (e.total.σ 0) hw).trans
      ((p.app_map 0 (SimplexCategory.σ (0 : Fin 1)).op v B₀ hb₀).trans
        (p.app_congr _ hB _ _)))
    exact (p.app_map c (SimplexCategory.σ (0 : Fin 1)).op w _ (out.single_mem_proper c _)).symm
  rw [PartialSystem.IsBoxValue.unique p (p.isBoxValue_boxMap ((X 0).left.σ 0 v)
    ⟨I, Or.inr ⟨c, h₀, h₁, hc⟩⟩) (Or.inr ⟨c, h₀, _, (X c).left.σ 0 w, hc, hw', rfl⟩)]
  exact hp c _ _ _ (isCoCartesianEdge_degenerateEdge (hX c) w)

/-- The components of the transport on the side are coCartesian. -/
theorem isCoCartesianEdge_sideMap (hX : ∀ i, IsCoCartesianFibration (X i).hom)
    (hp : PartialPreserves p)
    (k : ((X 0).left ⊗ (subsetCube.boundary.{u} n : SSet.{u})) _⦋0⦌) :
    IsCoCartesianEdge e.proj
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ sideMap p)) := by
  rw [component_eq]
  refine isCoCartesianEdge_boxMap p hX hp k.1 _ fun c hc h => ?_
  replace h := (out.mem_ofCube_iff _ _ c).1 h
  refine (out.mem_ofCube_iff _ _ c).2 (h.imp_right ?_)
  rintro ⟨l, hl, rfl⟩
  refine ⟨l, ?_, rfl⟩
  induction l using Fin.lastCases with
  | last => exact absurd (Fin.succ_last n) hc
  | cast l =>
    exact subsetCube.castSucc_mem_extend.2 ((subsetCube.castSucc_mem_extend.1 hl :))

/-- Every chain of two subsets out of `0` is the one of its members. -/
theorem eq_twoChain (J : (out.{u} (0 : Fin (n + 1))).obj (op ⦋1⦌)) :
    J = twoChain.{u} (subsetCube.chain_mono J.1 (Fin.zero_le 1)) (out.self_mem J 0) := by
  refine out.ext fun j => ?_
  fin_cases j <;> rfl

variable (L : (X 0).left ⊗ out.{u} (0 : Fin (n + 2)) ⟶ e.total)

/-- The faces of a transported triangle. -/
theorem δ_app_threeChain (k : Fin 3) (t : (X 0).left _⦋2⦌) {a b c : Finset (Fin (n + 2))}
    (hab : a ⊆ b) (hbc : b ⊆ c) (h₀ : 0 ∈ a) (J : (out.{u} (0 : Fin (n + 2))).obj (op ⦋1⦌))
    (hJ : ∀ j, ![a, b, c] (k.succAbove j) = out.mem J j) :
    e.total.δ k (L.app (op ⦋2⦌) (t, threeChain.{u} hab hbc h₀)) =
      L.app (op ⦋1⦌) ((X 0).left.δ k t, J) := by
  refine (NatTrans.naturality_apply L (SimplexCategory.δ k).op
    ((t, threeChain.{u} hab hbc h₀) :
      ((X 0).left ⊗ out.{u} (0 : Fin (n + 2))).obj (op ⦋2⦌))).symm.trans ?_
  exact congrArg (L.app (op ⦋1⦌)) (Prod.ext rfl (out.ext hJ))

/-- The long side of a transported triangle is coCartesian when the other two are. -/
theorem isCoCartesianEdge_long_chain (he : IsCoCartesianFamily e) (t : (X 0).left _⦋2⦌)
    {a b c : Finset (Fin (n + 2))} (hab : a ⊆ b) (hbc : b ⊆ c) (h₀ : 0 ∈ a)
    (h₂ : IsCoCartesianEdge e.proj
      (L.app (op ⦋1⦌) ((X 0).left.δ 2 t, twoChain.{u} hab h₀)))
    (h₀' : IsCoCartesianEdge e.proj
      (L.app (op ⦋1⦌) ((X 0).left.δ 0 t, twoChain.{u} hbc (hab h₀)))) :
    IsCoCartesianEdge e.proj
      (L.app (op ⦋1⦌) ((X 0).left.δ 1 t, twoChain.{u} (hab.trans hbc) h₀)) := by
  have h := isCoCartesianEdge_long he (L.app (op ⦋2⦌) (t, threeChain.{u} hab hbc h₀))
  rw [δ_app_threeChain L 2 t hab hbc h₀ (twoChain.{u} hab h₀) (fun j => by fin_cases j <;> rfl),
    δ_app_threeChain L 1 t hab hbc h₀ (twoChain.{u} (hab.trans hbc) h₀)
      (fun j => by fin_cases j <;> rfl),
    δ_app_threeChain L 0 t hab hbc h₀ (twoChain.{u} hbc (hab h₀))
      (fun j => by fin_cases j <;> rfl)] at h
  exact h h₂ h₀'

/-- The last side of a transported triangle is coCartesian when the other two are. -/
theorem isCoCartesianEdge_second_chain (he : IsCoCartesianFamily e) (t : (X 0).left _⦋2⦌)
    {a b c : Finset (Fin (n + 2))} (hab : a ⊆ b) (hbc : b ⊆ c) (h₀ : 0 ∈ a)
    (h₂ : IsCoCartesianEdge e.proj
      (L.app (op ⦋1⦌) ((X 0).left.δ 2 t, twoChain.{u} hab h₀)))
    (h₁ : IsCoCartesianEdge e.proj
      (L.app (op ⦋1⦌) ((X 0).left.δ 1 t, twoChain.{u} (hab.trans hbc) h₀))) :
    IsCoCartesianEdge e.proj
      (L.app (op ⦋1⦌) ((X 0).left.δ 0 t, twoChain.{u} hbc (hab h₀))) := by
  have h := isCoCartesianEdge_second he (L.app (op ⦋2⦌) (t, threeChain.{u} hab hbc h₀))
  rw [δ_app_threeChain L 2 t hab hbc h₀ (twoChain.{u} hab h₀) (fun j => by fin_cases j <;> rfl),
    δ_app_threeChain L 1 t hab hbc h₀ (twoChain.{u} (hab.trans hbc) h₀)
      (fun j => by fin_cases j <;> rfl),
    δ_app_threeChain L 0 t hab hbc h₀ (twoChain.{u} hbc (hab h₀))
      (fun j => by fin_cases j <;> rfl)] at h
  exact h h₂ h₁

/-- The first vertices are among all but the last. -/
theorem zero_mem_init : (0 : Fin (n + 2)) ∈ Finset.univ.erase (Fin.last (n + 1)) :=
  Finset.mem_erase.2 ⟨(Fin.last_pos).ne, Finset.mem_univ _⟩

/-- An extension of the transports of the box along which the components are coCartesian sends
coCartesian edges to coCartesian edges. -/
theorem isCoCartesianEdge_extension (he : IsCoCartesianFamily e)
    (hX : ∀ i, IsCoCartesianFibration (X i).hom) (hp : PartialPreserves p)
    (hprop : ∀ (x : (X 0).left _⦋1⦌) (I : (out.{u} (0 : Fin (n + 2))).obj (op ⦋1⦌))
      (hI : I ∈ (out.proper 0).obj (op ⦋1⦌)), L.app (op ⦋1⦌) (x, I) = p.app 0 x I hI)
    (hcomp : ∀ v : (X 0).left _⦋0⦌, IsCoCartesianEdge e.proj
      (L.app (op ⦋1⦌) ((X 0).left.σ 0 v,
        twoChain.{u} (Finset.subset_univ (Finset.univ.erase (Fin.last (n + 1)))) zero_mem_init)))
    {x : (X 0).left _⦋1⦌} (hx : IsCoCartesianEdge (X 0).hom x)
    (I : (out.{u} (0 : Fin (n + 2))).obj (op ⦋1⦌)) :
    IsCoCartesianEdge e.proj (L.app (op ⦋1⦌) (x, I)) := by
  have hdeg : ∀ v : (X 0).left _⦋0⦌, IsCoCartesianEdge (X 0).hom ((X 0).left.σ 0 v) :=
    fun v => isCoCartesianEdge_degenerateEdge (hX 0) v
  have hsmall : ∀ y {a b : Finset (Fin (n + 2))} (hab : a ⊆ b) (h₀ : 0 ∈ a),
      b ≠ Finset.univ → IsCoCartesianEdge (X 0).hom y →
        IsCoCartesianEdge e.proj (L.app (op ⦋1⦌) (y, twoChain.{u} hab h₀)) :=
    fun y a b hab h₀ hb hy => by
      rw [hprop y _ hb]
      exact hp 0 y _ hb hy
  have hzero : (0 : Fin (n + 2)) ∈ ({0} : Finset (Fin (n + 2))) := Finset.mem_singleton_self 0
  -- from `{0}` to any subset, in the fibre
  have hbase : ∀ (v : (X 0).left _⦋0⦌) {b : Finset (Fin (n + 2))} (hb : {0} ⊆ b),
      IsCoCartesianEdge e.proj
        (L.app (op ⦋1⦌) ((X 0).left.σ 0 v, twoChain.{u} hb hzero)) := by
    intro v b hb
    by_cases htop : b = Finset.univ
    swap
    · exact hsmall _ hb hzero htop (hdeg v)
    subst htop
    have h := isCoCartesianEdge_long_chain L he ((X 0).left.σ 1 ((X 0).left.σ 0 v))
      (Finset.singleton_subset_iff.2 (zero_mem_init (n := n)))
      (Finset.subset_univ (Finset.univ.erase (Fin.last (n + 1)))) hzero
    rw [show (X 0).left.δ 1 ((X 0).left.σ 1 ((X 0).left.σ 0 v)) = (X 0).left.σ 0 v from
        δ_comp_σ_self_apply (i := (1 : Fin 2)) _,
      show (X 0).left.δ 2 ((X 0).left.σ 1 ((X 0).left.σ 0 v)) = (X 0).left.σ 0 v from
        δ_comp_σ_succ_apply (i := (1 : Fin 2)) _,
      show (X 0).left.δ 0 ((X 0).left.σ 1 ((X 0).left.σ 0 v)) = (X 0).left.σ 0 v from
        (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans
          (congrArg _ (δ_comp_σ_self_apply (i := (0 : Fin 1)) _))] at h
    exact h (hsmall _ _ _ (fun h' => Finset.notMem_erase (Fin.last (n + 1)) Finset.univ
      (h'.symm ▸ Finset.mem_univ _)) (hdeg v)) (hcomp v)
  rw [eq_twoChain I]
  by_cases htop : out.mem I 1 = Finset.univ
  swap
  · exact hsmall _ _ _ htop hx
  -- from `{0}` to the top along `x`
  have hrow : IsCoCartesianEdge e.proj (L.app (op ⦋1⦌)
      (x, twoChain.{u} (b := out.mem I 1)
        (Finset.singleton_subset_iff.2 (out.self_mem I 1)) hzero)) := by
    have h := isCoCartesianEdge_long_chain L he ((X 0).left.σ 1 x) (a := {0}) (b := {0})
      (c := out.mem I 1) subset_rfl (Finset.singleton_subset_iff.2 (out.self_mem I 1)) hzero
    rw [show (X 0).left.δ 1 ((X 0).left.σ 1 x) = x from δ_comp_σ_self_apply (i := (1 : Fin 2)) _,
      show (X 0).left.δ 2 ((X 0).left.σ 1 x) = x from δ_comp_σ_succ_apply (i := (1 : Fin 2)) _,
      show (X 0).left.δ 0 ((X 0).left.σ 1 x) = (X 0).left.σ 0 ((X 0).left.δ 0 x) from
        δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _] at h
    refine h (hsmall _ _ _ (fun h' => ?_) hx) (hbase _ _)
    exact (Fin.last_pos (n := n)).ne
      (Finset.mem_singleton.1 (h'.symm ▸ Finset.mem_univ (Fin.last (n + 1)))).symm
  have h := isCoCartesianEdge_second_chain L he ((X 0).left.σ 0 x)
    (Finset.singleton_subset_iff.2 (out.self_mem I 0))
    (subsetCube.chain_mono I.1 (Fin.zero_le 1)) hzero
  rw [show (X 0).left.δ 0 ((X 0).left.σ 0 x) = x from δ_comp_σ_self_apply (i := (0 : Fin 2)) _,
    show (X 0).left.δ 1 ((X 0).left.σ 0 x) = x from δ_comp_σ_succ_apply (i := (0 : Fin 2)) _,
    show (X 0).left.δ 2 ((X 0).left.σ 0 x) = (X 0).left.σ 0 ((X 0).left.δ 1 x) from
      δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _] at h
  exact h (hbase _ _) hrow

/-- The bottom lies over the start of the base. -/
theorem bottomMap_proj : bottomMap p ≫ e.proj = ι₀ ≫ cubeBase (X := X) := by
  rw [bottomMap, Category.assoc, ← Category.comp_id e.proj, p.boxMap_proj]
  rfl

/-- The side lies over the base. -/
theorem sideMap_proj :
    sideMap p ≫ e.proj = ((X 0).left ◁ (subsetCube.boundary.{u} n).ι) ▷ Δ[1] ≫ cubeBase (X := X) := by
  rw [sideMap, Category.assoc, Category.assoc, ← Category.comp_id e.proj, p.boxMap_proj]
  rfl

/-- The side starts at the bottom. -/
theorem ι₀_sideMap :
    ι₀ ≫ sideMap p = ((X 0).left ◁ (subsetCube.boundary.{u} n).ι) ≫ bottomMap p :=
  rfl

/-- **Compatible transports on proper chains of a coCartesian family extend**, with preservation
of coCartesian edges. -/
theorem exists_system_preserves (he : IsCoCartesianFamily e)
    (hX : ∀ i, IsCoCartesianFibration (X i).hom) (hp : PartialPreserves p) :
    ∃ σ : System e X, SystemPreserves σ ∧
      ∀ (i : Fin (n + 2)) (d : SimplexCategoryᵒᵖ) (x : (X i).left.obj d)
        (I : (out.{u} i).obj d) (hI : I ∈ (out.proper i).obj d),
        (σ.map i).app d (x, I) = p.app i x I hI := by
  have : Mono ((X 0).left ◁ (subsetCube.boundary.{u} n).ι) := by
    have : ∀ d, Mono (((X 0).left ◁ (subsetCube.boundary.{u} n).ι).app d) := fun d =>
      (mono_iff_injective _).2 fun z z' h =>
        Prod.ext (congrArg Prod.fst h :) (Subtype.ext (congrArg Prod.snd h :))
    exact NatTrans.mono_of_mono_app _
  obtain ⟨G, hGp, hGi, hG₀, hGe⟩ := IsCoCartesianFibration.exists_coCartesian_homotopy_of_mono he
    ((X 0).left ◁ (subsetCube.boundary.{u} n).ι) (bottomMap p) (cubeBase (X := X)) (sideMap p)
    (bottomMap_proj p).symm (sideMap_proj p) (ι₀_sideMap p) (isCoCartesianEdge_sideMap p hX hp)
  let L : (X 0).left ⊗ out.{u} (0 : Fin (n + 2)) ⟶ e.total :=
    (X 0).left ◁ toTrace n ≫ (α_ _ _ _).inv ≫ G
  have hLp : L ≫ e.proj = (X 0).hom ⊗ₘ out.maxMap 0 := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine (congrArg (fun φ : ((X 0).left ⊗ subsetCube n) ⊗ Δ[1] ⟶ S ⊗ Δ[n + 1] =>
      φ.app d ((z.1, ((toTrace n).app d z.2).1), ((toTrace n).app d z.2).2)) hGp).trans ?_
    refine Prod.ext rfl ?_
    exact congrArg ((out.maxMap 0).app d) (congrArg
      (fun φ : out.{u} (0 : Fin (n + 2)) ⟶ out 0 => φ.app d z.2) (toTrace_ofTrace n))
  have hLbox : (X 0).left ◁ (out.box n).ι ≫ L = p.boxMap := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    have hback : (ofTrace n).app d ((toTrace n).app d z.2.1) = z.2.1 :=
      congrArg (fun φ : out.{u} (0 : Fin (n + 2)) ⟶ out 0 => φ.app d z.2.1) (toTrace_ofTrace n)
    change G.app d ((z.1, ((toTrace n).app d z.2.1).1), ((toTrace n).app d z.2.1).2) = _
    generalize hw : (toTrace n).app d z.2.1 = w at hback
    obtain h | h := (ofTrace_mem_box_iff w).1 (hback.symm ▸ z.2.2)
    · have hw₂ : w.2 = stdSimplex.const 1 0 d := out.stdSimplex_ext fun j =>
        le_antisymm (h ▸ (stdSimplex.objEquiv w.2).toOrderHom.monotone (Fin.le_last j))
          (Fin.zero_le _)
      obtain ⟨J, b⟩ := w
      obtain rfl : b = stdSimplex.const 1 0 d := hw₂
      refine (congrArg (fun φ : (X 0).left ⊗ subsetCube n ⟶ e.total => φ.app d (z.1, J))
        hG₀).trans ?_
      exact congrArg (fun I => p.boxMap.app d (z.1, I)) (Subtype.ext hback)
    · refine (congrArg (fun φ : ((X 0).left ⊗ (subsetCube.boundary.{u} n : SSet.{u})) ⊗ Δ[1] ⟶
        e.total => φ.app d ((z.1, ⟨w.1, h⟩), w.2)) hGi).trans ?_
      exact congrArg (fun I => p.boxMap.app d (z.1, I)) (Subtype.ext hback)
  refine ⟨p.extend L hLp hLbox, fun i => ?_,
    fun i _ x I hI => p.extend_map_app L hLp hLbox i x I hI⟩
  rintro ⟨x, I⟩ hx
  by_cases hi : i = 0
  · subst hi
    change IsCoCartesianEdge e.proj ((p.extendMap L 0).app _ (x, I))
    rw [PartialSystem.extendMap_zero]
    refine isCoCartesianEdge_extension p L he hX hp
      (fun y J hJ => (congrArg (fun φ : (X 0).left ⊗ (out.box.{u} n : SSet.{u}) ⟶ e.total =>
        φ.app _ (y, ⟨J, Or.inl hJ⟩)) hLbox).trans (p.boxMap_eq_app y ⟨J, Or.inl hJ⟩ hJ))
      (fun v => ?_) hx I
    have hG := hGe (v, subsetCube.mk (fun _ => Finset.univ) fun _ _ _ => subset_rfl)
    replace hG := Eq.mp (congrArg (IsCoCartesianEdge e.proj) (component_eq G _)) hG
    have hL : L.app (op ⦋1⦌) ((X 0).left.σ 0 v,
        twoChain.{u} (Finset.subset_univ (Finset.univ.erase (Fin.last (n + 1)))) zero_mem_init) =
          G.app (op ⦋1⦌) (((X 0).left ⊗ subsetCube n).σ 0
            (v, subsetCube.mk (fun _ => Finset.univ) fun _ _ _ => subset_rfl),
              SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := by
      have hz := toTrace_twoChain.{u} n
      exact congrArg (fun w : (subsetCube.{u} n ⊗ Δ[1]).obj (op ⦋1⦌) =>
        G.app (op ⦋1⦌) (((X 0).left.σ 0 v, w.1), w.2)) hz
    exact Eq.mpr (congrArg (IsCoCartesianEdge e.proj) hL) hG
  · change IsCoCartesianEdge e.proj ((p.extendMap L i).app _ (x, I))
    rw [p.extendMap_of_ne_zero L hi]
    exact hp i x I _ hx

end Lift

/-- Partial transports from faces that preserve coCartesian edges preserve them. -/
theorem partialPreserves_toPartialSystem {e : Family (S ⊗ Δ[n + 1])} {X : Fin (n + 2) → Over S}
    (he : IsCoCartesianFamily e)
    (σ : ∀ v : Fin (n + 2), System (e.pull (S ◁ SSet.stdSimplex.map (SimplexCategory.δ v)))
      fun a => X ((SimplexCategory.δ v).toOrderHom a))
    (hσ : FaceSystems.Agree σ) (hpres : ∀ v, SystemPreserves (σ v)) :
    PartialPreserves
      (FaceSystems.toPartialSystem (j := 𝟙 _) σ (fun _ => Category.comp_id _) hσ) := by
  intro i x I hI hx
  obtain ⟨v, a, ha, x', J, hx', -, hz⟩ := FaceSystems.isFaceValue_faceMap (j := 𝟙 _) σ (fun _ => Category.comp_id _) hσ x hI
  refine Eq.mpr (congrArg (IsCoCartesianEdge e.proj) hz) ?_
  refine (isCoCartesianEdge_app_iff_of_isPullback he (isPullback_pullMap e _) _).2
    (hpres v a (x', J) ?_)
  subst ha
  rwa [eq_of_heq hx']

/-- The system of a coCartesian family over `Δ[0]` is coCartesian. -/
theorem isCoCartesianSimplex_ofTotalZero {e : Family (S ⊗ Δ[0])} (he : IsCoCartesianFamily e) :
    IsCoCartesianSimplex ⦋0⦌ ⟨e, System.totalOver e, System.ofTotalZero e⟩ := by
  let j : S ⟶ S ⊗ Δ[0] := lift (𝟙 S) (SSet.stdSimplex.isTerminalObj₀.from S)
  have hj : fst S (Δ[0] : SSet.{u}) ≫ j = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [j])
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have : IsIso j := ⟨fst _ _, by simp [j], hj⟩
  have sq : IsPullback (𝟙 e.total) (e.proj ≫ fst S Δ[0]) e.proj j :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.assoc, hj, Category.comp_id]⟩
  exact ⟨he, fun _ => IsCoCartesianFibration.of_isPullback sq he, fun _ z hz =>
    (isCoCartesianEdge_app_iff_of_isPullback he sq z.1).2 hz⟩

variable (S)

/-- Coherent coCartesian families with systems forget to coCartesian families by a trivial
fibration. -/
theorem trivialFibrations_coCartesianSystemsToFamilies :
    SSet.trivialFibrations (coCartesianSystemsToFamilies S) := by
  refine trivialFibrations_systemCategoryForget _ (fun e he => ?_)
    fun n e he q hq hfam hcompat => ?_
  · have he' := (onSimplices_isCoCartesianFamily_iff e).1 he
    exact ⟨_, isCoCartesianSimplex_ofTotalZero he', rfl⟩
  · have he' := (onSimplices_isCoCartesianFamily_iff e).1 he
    obtain ⟨X, σ, hσ, hagree, hX⟩ := SystemSimplex.exists_agree e q hfam hcompat
    have hXc : ∀ i, IsCoCartesianFibration (X i).hom := fun i => by
      obtain ⟨v, hv⟩ := exists_ne i
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hv.symm
      change IsCoCartesianFibration (X ((SimplexCategory.δ v).toOrderHom a)).hom
      rw [← hX v a]
      exact (hq v).obj a
    have hpres : ∀ v, SystemPreserves (σ v) := fun v => by
      have h := hq v
      rw [hσ v] at h
      exact h.preserves
    obtain ⟨τ, hτp, hτ⟩ := exists_system_preserves
      (FaceSystems.toPartialSystem (j := 𝟙 _) σ (fun _ => Category.comp_id _) hagree) he' hXc
      (partialPreserves_toPartialSystem he' σ hagree hpres)
    refine ⟨⟨e, X, τ⟩, ⟨he', hXc, hτp⟩, rfl, fun v => ?_⟩
    rw [hσ v]
    exact FaceSystems.restrict_eq (j := 𝟙 _) σ (fun _ => Category.comp_id _) hagree τ hτ v

/-- **CoCartesian systems map to functors into the universe of coCartesian families by a trivial
fibration.** -/
theorem trivialFibrations_coCartesianSystemsToFunctors :
    SSet.trivialFibrations (coCartesianSystemsToFunctors S) := by
  have e : Arrow.mk (coCartesianSystemsToFamilies S) ≅
      Arrow.mk (coCartesianSystemsToFunctors S) :=
    Arrow.isoMk (Iso.refl _) (Family.familyCategoryIso S) (Category.id_comp _)
  exact ((MorphismProperty.monomorphisms SSet.{u + 1}).rlp.arrow_mk_iso_iff e).1
    (trivialFibrations_coCartesianSystemsToFamilies S)

end InfinityCat.Straightening
