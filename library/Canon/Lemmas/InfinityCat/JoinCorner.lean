import Canon.Lemmas.InfinityCat.FamilyImage
import Canon.Lemmas.InfinityCat.JoinExtension

/-!
# Values of a family on the corner of the cube of a join

The chains of paths through the levels of the join `Δ[n + 1] ⋆ P` are a face of the cube of the
chains of paths through the levels to a top vertex.  A coherent family on the faces of the join
has a value on every chain of paths glued from one in the corner of the cube, all faces but the
one through the last level, and these values are natural, absorb composition and are known from
those on the levels on the last face.

## Main definitions and results

* `InfinityCat.ConeCylinder.cubeFace`, `InfinityCat.ConeCylinder.levelCorner`;
* `InfinityCat.ConeCylinder.cornerValue`, `InfinityCat.ConeCylinder.faceValue` and their laws.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite CoherentNerve

namespace InfinityCat.ConeCylinder

variable {n m l : ℕ}

/-- The levels in the cube, as an embedding. -/
def cubeEmb (n : ℕ) : Level.{v} (n + 1) ↪o Level.{v} (n + 2) :=
  OrderEmbedding.ofMapLEIff (cubeVertex n) fun _ _ => Iff.rfl

/-- The last level lies below the top. -/
theorem cubeVertex_lt_top (a : Level.{v} (n + 1)) : cubeVertex n a < topVertex n :=
  show a.down.val < n + 2 from a.down.isLt

/-- A chain of paths from the last level to the top is the edge. -/
theorem eq_edge_top {d : SimplexCategoryᵒᵖ}
    (b : (Chains (cubeVertex.{v} n ⟨Fin.last (n + 1)⟩) (topVertex n)).obj d) :
    b = Chains.edge _ _ (cubeVertex_lt_top _).le d :=
  Chains.eq_edge _ (fun x hx => show n + 2 ≤ x.down.val from hx) b

/-- The chains of paths through the levels, continued to the top: the face of the cube through
the last level. -/
noncomputable def cubeFace (n : ℕ) :
    Chains (⟨0⟩ : Level.{v} (n + 1)) ⟨Fin.last (n + 1)⟩ ⟶
      Chains (cubeVertex n ⟨0⟩) (topVertex n) where
  app d := ↾fun q => Chains.comp (Chains.push (cubeVertex n) q)
    (Chains.edge _ _ (cubeVertex_lt_top _).le d)
  naturality _ _ _ := by
    ext q
    exact Chains.ext fun _ => rfl

instance : Mono (cubeFace.{v} n) := by
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun d => (mono_iff_injective _).2 fun q q' h => ?_
  have hcut : ∀ r : (Chains (⟨0⟩ : Level.{v} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d,
      Chains.cutLeft (cubeVertex n ⟨Fin.last (n + 1)⟩) (show (0 : ℕ) ≤ _ from Nat.zero_le _)
        ((cubeFace n).app d r) = Chains.push (cubeVertex n) r :=
    fun r => Chains.cutLeft_comp _ _ _
  have h' : Chains.push (cubeVertex n) q = Chains.push (cubeVertex n) q' :=
    (hcut q).symm.trans ((congrArg (Chains.cutLeft _ _) h).trans (hcut q'))
  exact (Chains.pull_push (cubeEmb n) q).symm.trans
    ((congrArg (Chains.pull (cubeEmb n)) h').trans (Chains.pull_push (cubeEmb n) q'))

/-- All faces of the cube but the one through the last level. -/
abbrev levelCorner (n : ℕ) : (Chains (cubeVertex.{v} n ⟨0⟩) (topVertex n)).Subcomplex :=
  cubeCorner (cubeVertex n ⟨0⟩) (cubeVertex n ⟨Fin.last (n + 1)⟩) (topVertex n)

/-- A vertex of the cube below the top is a level. -/
theorem exists_cubeVertex_eq {c : Level.{v} (n + 2)} (hc : c < topVertex n) :
    ∃ e, cubeVertex n e = c :=
  ⟨⟨⟨c.down.val, show c.down.val < n + 2 from hc⟩⟩, rfl⟩

variable {d : SimplexCategoryᵒᵖ}

/-- A chain of paths in the corner misses a level or passes through an inner level. -/
theorem corner_cases {b : (Chains (cubeVertex n (⟨0⟩ : Level.{v} (n + 1))) (topVertex n)).obj d}
    (hb : b ∈ (levelCorner n).obj d) :
    (∃ c, cubeVertex n c ∉ Chains.support b) ∨
      ∃ (e : Level.{v} (n + 1)) (q : (Chains ⟨0⟩ e).obj d)
        (b₂ : (Chains (cubeVertex n e) (topVertex n)).obj d),
        e ≠ ⟨0⟩ ∧ e ≠ ⟨Fin.last (n + 1)⟩ ∧ Chains.comp (Chains.push (cubeVertex n) q) b₂ = b := by
  rcases hb with ⟨c, -, hc₂, hc⟩ | ⟨c, hc₁, hc₂, hc₃, hc⟩ <;>
    obtain ⟨e, rfl⟩ := exists_cubeVertex_eq hc₂
  · exact Or.inl ⟨e, fun ⟨i, hi⟩ => hc i hi⟩
  · refine Or.inr ?_
    obtain ⟨b₁, b₂, rfl⟩ : ∃ b₁ b₂, Chains.comp (a := cubeVertex n ⟨0⟩) (c := cubeVertex n e)
        b₁ b₂ = b := ⟨_, _, Chains.comp_cutLeft_cutRight hc₁.le hc₂.le b hc⟩
    obtain ⟨q, rfl⟩ : ∃ q : (Chains (⟨0⟩ : Level.{v} (n + 1)) e).obj d,
        Chains.push (cubeVertex n) q = b₁ :=
      ⟨Chains.pull (cubeEmb n) (i := ⟨0⟩) (j := e) b₁,
        (Chains.push_pull (cubeEmb n) (i := ⟨0⟩) (j := e) b₁ fun v hv =>
          exists_cubeVertex_eq (lt_of_le_of_lt (Chains.mem_support_le hv) hc₂) :)⟩
    exact ⟨e, q, b₂, fun h => hc₁.ne (congrArg _ h.symm), fun h => hc₃ (congrArg _ h), rfl⟩

/-- A chain of paths that misses a level is in the corner. -/
theorem mem_levelCorner_of_notMem
    {b : (Chains (cubeVertex n (⟨0⟩ : Level.{v} (n + 1))) (topVertex n)).obj d}
    {c : Level.{v} (n + 1)} (hc : cubeVertex n c ∉ Chains.support b) :
    b ∈ (levelCorner n).obj d :=
  Or.inl ⟨cubeVertex n c, lt_of_le_of_ne (show (0 : ℕ) ≤ _ from Nat.zero_le _)
    fun h => hc (h ▸ Chains.left_mem_support b), cubeVertex_lt_top c, fun i hi => hc ⟨i, hi⟩⟩

/-- A chain of paths through an inner level is in the corner. -/
theorem comp_mem_levelCorner {e : Level.{v} (n + 1)} (he : e ≠ ⟨0⟩)
    (he' : e ≠ ⟨Fin.last (n + 1)⟩) (q : (Chains (⟨0⟩ : Level.{v} (n + 1)) e).obj d)
    (b : (Chains (cubeVertex n e) (topVertex n)).obj d) :
    Chains.comp (Chains.push (cubeVertex n) q) b ∈ (levelCorner n).obj d :=
  Or.inr ⟨cubeVertex n e, lt_of_le_of_ne (show (0 : ℕ) ≤ _ from Nat.zero_le _)
    fun h => he ((cubeEmb n).injective h).symm, cubeVertex_lt_top e,
    fun h => he' ((cubeEmb n).injective h), Chains.comp_mem_through _ _⟩

/-- The last level is not missed by a continued chain of paths, and other levels only where the
chain misses them. -/
theorem notMem_support_cubeFace_iff {c : Level.{v} (n + 1)}
    (q : (Chains (⟨0⟩ : Level.{v} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d) :
    cubeVertex n c ∉ Chains.support ((cubeFace n).app d q) ↔ c ∉ Chains.support q := by
  refine not_congr ⟨?_, fun h => ?_⟩
  · rintro ⟨i, (⟨w, hw, e⟩ | h)⟩
    · obtain rfl := (cubeEmb n).injective e
      exact ⟨i, hw⟩
    · rcases (show cubeVertex n c ∈ ({cubeVertex n ⟨Fin.last (n + 1)⟩, topVertex n} : Set _) from h)
        with h | h
      · exact (cubeEmb n).injective h ▸ Chains.right_mem_support q
      · exact absurd h (cubeVertex_lt_top c).ne
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, Or.inl ⟨c, hi, rfl⟩⟩

/-- A chain of levels whose continuation is in the corner misses a level or passes through an
inner one. -/
theorem face_cases {q : (Chains (⟨0⟩ : Level.{v} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d}
    (hq : (cubeFace n).app d q ∈ (levelCorner n).obj d) :
    (∃ c, c ∉ Chains.support q) ∨
      ∃ (e : Level.{v} (n + 1)) (q₁ : (Chains ⟨0⟩ e).obj d)
        (q₂ : (Chains e ⟨Fin.last (n + 1)⟩).obj d),
        e ≠ ⟨0⟩ ∧ e ≠ ⟨Fin.last (n + 1)⟩ ∧ Chains.comp q₁ q₂ = q := by
  rcases hq with ⟨c, -, hc₂, hc⟩ | ⟨c, hc₁, hc₂, hc₃, hc⟩ <;>
    obtain ⟨e, rfl⟩ := exists_cubeVertex_eq hc₂
  · exact Or.inl ⟨e, (notMem_support_cubeFace_iff q).1 fun ⟨i, hi⟩ => hc i hi⟩
  · refine Or.inr ⟨e, Chains.cutLeft e (Fin.zero_le _) q, Chains.cutRight e (Fin.le_last _) q,
      fun h => hc₁.ne (congrArg _ h.symm), fun h => hc₃ (congrArg _ h),
      Chains.comp_cutLeft_cutRight _ _ q fun i => ?_⟩
    rcases hc i with ⟨w, hw, e'⟩ | h
    · exact (cubeEmb n).injective e' ▸ hw
    · rcases (show cubeVertex n e ∈ ({cubeVertex n ⟨Fin.last (n + 1)⟩, topVertex n} : Set _) from h)
        with h | h
      · exact absurd h hc₃
      · exact absurd h hc₂.ne

section Family

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
variable {Q : Type (max u v)} [Category.{max u v} Q]
variable {obj : WithInitial Q × Fin (n + 2) → C}

/-- A chain of paths to a level that misses the last level. -/
theorem isKnown_push_levelVertex {ρ : ComposableArrows Q m} {a e : Level.{v} (n + 1)}
    (he : e ≠ ⟨Fin.last (n + 1)⟩) (q : (Chains a e).obj d) :
    Family.IsKnown (joinFaces Q n) (joinChain n ρ) (Chains.push (levelVertex n m) q) :=
  isKnown_joinChain_of_notMem (c := ⟨Fin.last (n + 1)⟩) fun h => by
    have h' := Chains.mem_support_le h
    exact he (le_antisymm (Fin.le_last _) (show Fin.last (n + 1) ≤ e.down from h'))

/-- A glued chain of paths from a level other than the first misses the first. -/
theorem isKnown_glue_of_ne {ρ : ComposableArrows Q m} {e : Level.{v} (n + 1)} (he : e ≠ ⟨0⟩)
    {j : Level.{v} m} (b : (Chains (cubeVertex n e) (topVertex n)).obj d)
    (t : (Chains (apex m) (aboveApex m j)).obj d) :
    Family.IsKnown (joinFaces Q n) (joinChain n ρ) (glue b t) :=
  isKnown_joinChain_of_notMem (c := ⟨0⟩) fun h => by
    have h₀ := Chains.le_of_mem_support h
    have h' : e.down.val ≤ 0 := h₀
    exact he (ULift.ext _ _ (Fin.ext (Nat.le_zero.1 h')))

/-- A glued chain of paths in the corner is a composite of two known ones. -/
theorem isSplit_glue (ρ : ComposableArrows Q m) {j : Level.{v} m}
    {b : (Chains (cubeVertex n (⟨0⟩ : Level.{v} (n + 1))) (topVertex n)).obj d}
    (hb : b ∈ (levelCorner n).obj d) (t : (Chains (apex m) (aboveApex m j)).obj d) :
    Family.IsSplit (joinFaces Q n) (joinChain n ρ) (glue b t) := by
  rcases corner_cases hb with ⟨c, hc⟩ | ⟨e, q, b₂, he, he', rfl⟩
  · have h := isKnown_joinChain_of_notMem.{v, u} (ρ := ρ)
      (levelVertex_notMem_support_glue b t hc)
    exact ⟨_, Chains.id _ d, glue b t, Chains.id_comp _, h.mono fun w hw => by
      rw [Chains.support_id, Set.mem_singleton_iff] at hw
      rw [hw]
      exact Chains.left_mem_support _, h⟩
  · exact ⟨_, _, _, (glue_comp_level t q b₂).symm, isKnown_push_levelVertex he' q,
      isKnown_glue_of_ne he b₂ t⟩

/-- A chain of levels with continuation in the corner is a composite of two known ones. -/
theorem isSplit_face {q : (Chains (⟨0⟩ : Level.{v} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d}
    (hq : (cubeFace n).app d q ∈ (levelCorner n).obj d) :
    Family.IsSplit (joinFaces Q n) (starChain Q n) q := by
  rcases face_cases hq with ⟨c, hc⟩ | ⟨e, q₁, q₂, he, he', rfl⟩
  · have h := isKnown_starChain_of_notMem (Q := Q) hc
    exact ⟨_, Chains.id _ d, q, Chains.id_comp _, h.mono fun w hw => by
      rw [Chains.support_id, Set.mem_singleton_iff] at hw
      rw [hw]
      exact Chains.left_mem_support _, h⟩
  · exact ⟨e, q₁, q₂, rfl, isKnown_starChain_of_notMem (c := ⟨Fin.last (n + 1)⟩) fun h =>
      he' (le_antisymm (Fin.le_last _) (Chains.mem_support_le h)),
      isKnown_starChain_of_notMem (c := ⟨0⟩) fun h =>
        he (le_antisymm (Chains.le_of_mem_support h) (Fin.zero_le _))⟩

variable (F : CoherentNerve.Family (joinFaces Q n) obj)

/-- The value of a family at a glued chain of paths in the corner. -/
noncomputable def cornerValue (ρ : ComposableArrows Q m) (j : Level.{v} m)
    (b : (Chains (cubeVertex n (⟨0⟩ : Level.{v} (n + 1))) (topVertex n)).obj d)
    (hb : b ∈ (levelCorner n).obj d) (t : (Chains (apex m) (aboveApex m j)).obj d) :
    (sHom (obj (.star, 0)) (obj (.of (ρ.obj j.down), Fin.last (n + 1)))).obj d :=
  sCast (congrArg obj (joinChain_obj_levelVertex ρ (⟨0⟩ : Level.{v} (n + 1))))
    (congrArg obj (joinChain_obj_baseVertex ρ j)) (F.splitValue _ _ (isSplit_glue ρ hb t))

/-- The value of a family at a chain of levels with continuation in the corner. -/
noncomputable def faceValue (q : (Chains (⟨0⟩ : Level.{v} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d)
    (hq : (cubeFace n).app d q ∈ (levelCorner n).obj d) :
    (sHom (obj (.star, 0)) (obj (.star, Fin.last (n + 1)))).obj d :=
  F.splitValue (starChain Q n) q (isSplit_face hq)

variable {ρ : ComposableArrows Q m} {j : Level.{v} m}
  {b : (Chains (cubeVertex n (⟨0⟩ : Level.{v} (n + 1))) (topVertex n)).obj d}
  (hb : b ∈ (levelCorner n).obj d) (t : (Chains (apex m) (aboveApex m j)).obj d)
  {q : (Chains (⟨0⟩ : Level.{v} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d}
  (hq : (cubeFace n).app d q ∈ (levelCorner n).obj d)

/-- The value at the corner commutes with the simplicial operators. -/
theorem cornerValue_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (hb' : (Chains _ _).map θ b ∈ (levelCorner n).obj d') :
    cornerValue F ρ j ((Chains _ _).map θ b) hb' ((Chains _ _).map θ t) =
      (sHom _ _).map θ (cornerValue F ρ j b hb t) := by
  refine (congrArg (sCast _ _) ?_).trans (sCast_map _ _ θ _).symm
  have hs := isSplit_glue ρ hb' ((Chains _ _).map θ t)
  change F.splitValue _ _ hs = _
  revert hs
  rw [glue_map]
  intro hs
  exact F.splitValue_map θ _ _ hs

/-- The value at the corner is natural in the chain. -/
theorem cornerValue_comap (g : ⦋l⦌ ⟶ ⦋m⦌) (i : Level.{v} l)
    (t : (Chains (apex l) (aboveApex l i)).obj d) :
    cornerValue F ρ (levelMap g i) b hb (Chains.push (coneMap g) t) =
      cornerValue F (ρ.whiskerLeft (SimplexCategory.toCat.map g).toFunctor) i b hb t := by
  apply eq_of_sigma_eq
  refine (mk_sCast _ _ _).trans (Eq.trans ?_ (mk_sCast _ _ _).symm)
  have congr : ∀ {p p' : Σ x y : Level.{v} (n + 1 + (m + 1)), (Chains x y).obj d}, p = p' →
      ∀ h h', (⟨_, _, F.splitValue (joinChain n ρ) p.2.2 h⟩ : Σ X Y : C, (sHom X Y).obj d) =
        ⟨_, _, F.splitValue (joinChain n ρ) p'.2.2 h'⟩ := by
    rintro p _ rfl h h'
    rfl
  have congr' : ∀ {x x' : ComposableArrows (WithInitial Q × Fin (n + 2)) (n + 1 + (l + 1))},
      x = x' → ∀ {a c} (s : (Chains a c).obj d) h h',
        (⟨_, _, F.splitValue x s h⟩ : Σ X Y : C, (sHom X Y).obj d) =
          ⟨_, _, F.splitValue x' s h'⟩ := by
    rintro x _ rfl a c s h h'
    rfl
  have hsplit : Family.IsSplit (joinFaces Q n)
      ((joinChain n ρ).whiskerLeft (SimplexCategory.toCat.map (joinMap n g)).toFunctor)
      (glue b t) := by
    rw [joinChain_whiskerLeft]
    exact isSplit_glue _ hb t
  have hpush : Family.IsSplit (joinFaces Q n) (joinChain n ρ)
      (Chains.push (vertexMap (joinMap n g)) (glue b t)) := by
    obtain ⟨e, s₁, s₂, h, h₁, h₂⟩ := hsplit
    exact ⟨_, _, _, (Chains.push_comp _ s₁ s₂).symm.trans (congrArg _ h),
      (Family.isKnown_push_iff _ s₁).2 h₁, (Family.isKnown_push_iff _ s₂).2 h₂⟩
  exact ((congr (sigma_push_joinMap_glue b t g) hpush _).symm.trans
    (F.sigma_splitValue_push (joinMap n g) (glue b t) hpush hsplit)).trans
    (congr' (joinChain_whiskerLeft ρ g) _ _ _)

/-- The value at the corner absorbs the chain of the base. -/
theorem cornerValue_comp {i : Level.{v} m} (t : (Chains (apex m) (aboveApex m i)).obj d)
    (u : (Chains i j).obj d) :
    cornerValue F ρ j b hb (Chains.comp t (Chains.push (aboveApex m) u)) =
      sComp (cornerValue F ρ i b hb t) (F.app ⟨baseChain n ρ, baseChain_mem ρ⟩ i j d u) := by
  apply eq_of_sigma_eq
  refine (mk_sCast _ _ _).trans ?_
  have hu : Family.IsKnown (joinFaces Q n) (joinChain n ρ) (Chains.push (baseVertex n m) u) := by
    refine Family.isKnown_push_of_mem (h := baseIncl n m) ?_ u
    rw [joinChain_baseIncl]
    exact baseChain_mem ρ
  refine Eq.trans ?_ (sigma_sComp_congr (mk_sCast _ _ _).symm (sigma_value_base F u hu))
  refine congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : C, (sHom X Y).obj d)) ?_
  revert b
  intro b hb
  have e := glue_comp_base b t u
  have hs := isSplit_glue ρ hb (Chains.comp t (Chains.push (aboveApex m) u))
  change F.splitValue _ _ hs = _
  revert hs
  rw [e]
  intro hs
  rcases corner_cases hb with ⟨c, hc⟩ | ⟨a, q, b₂, ha, ha', rfl⟩
  · have h := isKnown_joinChain_of_notMem.{v, u} (ρ := ρ)
      (levelVertex_notMem_support_glue b t hc)
    rw [F.splitValue_comp _ _ h hu, F.splitValue_of_known _ h]
  · have key : ∀ (s : _) (hs' : Family.IsSplit (joinFaces Q n) (joinChain n ρ) s),
        s = Chains.comp (Chains.push (levelVertex n m) q) (glue b₂ t) →
          F.splitValue (joinChain n ρ) s hs' = sComp (F.value _ _ (isKnown_push_levelVertex ha' q))
            (F.value _ _ (isKnown_glue_of_ne ha b₂ t)) := by
      rintro s hs' rfl
      exact F.splitValue_comp _ _ _ _ hs'
    have hk : Family.IsKnown (joinFaces Q n) (joinChain n ρ)
        (Chains.comp (glue b₂ t) (Chains.push (baseVertex n m) u)) := by
      rw [← glue_comp_base]
      exact isKnown_glue_of_ne ha b₂ _
    rw [key _ _ (glue_comp_level t q b₂), sComp_assoc,
      ← F.value_comp _ _ hk (isKnown_glue_of_ne ha b₂ t) hu]
    have key' : ∀ (s : _) (hs' : Family.IsSplit (joinFaces Q n) (joinChain n ρ) s),
        s = Chains.comp (Chains.push (levelVertex n m) q)
          (Chains.comp (glue b₂ t) (Chains.push (baseVertex n m) u)) →
          F.splitValue (joinChain n ρ) s hs' =
            sComp (F.value _ _ (isKnown_push_levelVertex ha' q)) (F.value _ _ hk) := by
      rintro s hs' rfl
      exact F.splitValue_comp _ _ _ _ hs'
    exact key' _ hs ((congrArg (fun s => Chains.comp s _) (glue_comp_level t q b₂)).trans
      (Chains.comp_assoc _ _ _))

/-- A chain of paths whose glued chain is known is in the corner. -/
theorem mem_levelCorner_of_isKnown {t : (Chains (apex m) (aboveApex m j)).obj d}
    {b : (Chains (cubeVertex n (⟨0⟩ : Level.{v} (n + 1))) (topVertex n)).obj d}
    (h : Family.IsKnown (joinFaces Q n) (joinChain n ρ) (glue b t)) :
    b ∈ (levelCorner n).obj d := by
  obtain ⟨c, hc⟩ := exists_notMem_of_isKnown h
  refine mem_levelCorner_of_notMem (c := c) fun ⟨i, hi⟩ => hc ⟨i, ?_, ?_⟩
  · rwa [toLevelTop_levelVertex]
  · rw [toBaseVertex_levelVertex]
    exact (t.obj i).left

/-- At known vertices the value at the corner is the value. -/
theorem sigma_cornerValue_of_isKnown
    (h : Family.IsKnown (joinFaces Q n) (joinChain n ρ) (glue b t)) :
    (⟨_, _, cornerValue F ρ j b hb t⟩ : Σ X Y : C, (sHom X Y).obj d) =
      ⟨_, _, F.value _ _ h⟩ :=
  (mk_sCast _ _ _).trans (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : C, (sHom X Y).obj d))
    (F.splitValue_of_known _ h _))

/-- Through an inner level the value at the corner is the composite of the values. -/
theorem sigma_cornerValue_comp {e : Level.{v} (n + 1)} (he : e ≠ ⟨0⟩)
    (he' : e ≠ ⟨Fin.last (n + 1)⟩) (q : (Chains (⟨0⟩ : Level.{v} (n + 1)) e).obj d)
    (b : (Chains (cubeVertex n e) (topVertex n)).obj d) :
    (⟨_, _, cornerValue F ρ j _ (comp_mem_levelCorner he he' q b) t⟩ :
      Σ X Y : C, (sHom X Y).obj d) = ⟨_, _, sComp (F.value _ _ (isKnown_push_levelVertex he' q))
        (F.value _ _ (isKnown_glue_of_ne (ρ := ρ) he b t))⟩ := by
  refine (mk_sCast _ _ _).trans (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : C, (sHom X Y).obj d)) ?_)
  have e := glue_comp_level t q b
  have hs := isSplit_glue ρ (comp_mem_levelCorner he he' q b) t
  change F.splitValue _ _ hs = _
  revert hs
  rw [e]
  intro hs
  exact F.splitValue_comp _ _ _ _ hs

/-- On the face through the last level the value at the corner is the value on the levels
followed by the value in the cone. -/
theorem cornerValue_cubeFace :
    cornerValue F ρ j _ hq t = sComp (faceValue F q hq)
      (F.app ⟨lastCone n ρ, lastCone_mem ρ⟩ (apex m) (aboveApex m j) d t) := by
  apply eq_of_sigma_eq
  let e₀ := Chains.edge _ _ (cubeVertex_lt_top (⟨Fin.last (n + 1)⟩ : Level.{v} (n + 1))).le d
  have h0 : (⟨Fin.last (n + 1)⟩ : Level.{v} (n + 1)) ≠ ⟨0⟩ := fun h =>
    Nat.succ_ne_zero n (congrArg (fun a => a.down.val) h)
  have hlast : Family.IsKnown (joinFaces Q n) (joinChain n ρ) (glue e₀ t) :=
    isKnown_glue_of_ne h0 e₀ t
  have hglue := glue_comp_level t q e₀
  rcases face_cases hq with ⟨c, hc⟩ | ⟨a, q₁, q₂, ha, ha', rfl⟩
  · have hq' : Family.IsKnown (joinFaces Q n) (starChain Q n) q := isKnown_starChain_of_notMem hc
    have hq'' : Family.IsKnown (joinFaces Q n) (joinChain n ρ) (Chains.push (levelVertex n m) q) :=
      isKnown_joinChain_of_notMem (c := c) fun h => hc (by
        rw [Chains.support_push] at h
        obtain ⟨w, hw, e⟩ := h
        exact (levelEmb.{v} n m).injective e ▸ hw)
    refine (mk_sCast _ _ _).trans ?_
    have hs := isSplit_glue ρ hq t
    refine (?_ : (⟨_, _, F.splitValue _ _ hs⟩ : Σ X Y : C, (sHom X Y).obj d) = _)
    revert hs
    rw [show glue ((cubeFace n).app d q) t = _ from hglue]
    intro hs
    rw [F.splitValue_comp _ _ hq'' hlast]
    refine sigma_sComp_congr ?_ (sigma_value_lastCone F e₀ t hlast)
    exact (sigma_value_levels F q hq'' hq').trans
      (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : C, (sHom X Y).obj d))
        (F.splitValue_of_known q hq' _).symm)
  · have hk₁ : Family.IsKnown (joinFaces Q n) (starChain Q n) q₁ :=
      isKnown_starChain_of_notMem (c := ⟨Fin.last (n + 1)⟩) fun h =>
        ha' (le_antisymm (Fin.le_last _) (Chains.mem_support_le h))
    have hk₂ : Family.IsKnown (joinFaces Q n) (starChain Q n) q₂ :=
      isKnown_starChain_of_notMem (c := ⟨0⟩) fun h =>
        ha (le_antisymm (Chains.le_of_mem_support h) (Fin.zero_le _))
    have hk₂' : Family.IsKnown (joinFaces Q n) (joinChain n ρ)
        (Chains.push (levelVertex n m) q₂) :=
      isKnown_joinChain_of_notMem (c := ⟨0⟩) fun h => by
        have h₀ := Chains.le_of_mem_support h
        have h' : a.down.val ≤ 0 := h₀
        exact ha (ULift.ext _ _ (Fin.ext (Nat.le_zero.1 h')))
    have hk : Family.IsKnown (joinFaces Q n) (joinChain n ρ)
        (Chains.comp (Chains.push (levelVertex n m) q₂) (glue e₀ t)) := by
      rw [← glue_comp_level]
      exact isKnown_glue_of_ne ha _ t
    refine (mk_sCast _ _ _).trans ?_
    have hs := isSplit_glue ρ hq t
    refine (?_ : (⟨_, _, F.splitValue _ _ hs⟩ : Σ X Y : C, (sHom X Y).obj d) = _)
    revert hs
    rw [show glue ((cubeFace n).app d (Chains.comp q₁ q₂)) t = _ from hglue, Chains.push_comp,
      Chains.comp_assoc]
    intro hs
    rw [F.splitValue_comp _ _ (isKnown_push_levelVertex ha' q₁) hk,
      F.value_comp _ _ hk hk₂' hlast, ← sComp_assoc]
    refine sigma_sComp_congr ?_ (sigma_value_lastCone F e₀ t hlast)
    refine (sigma_sComp_congr (sigma_value_levels F q₁ _ hk₁)
      (sigma_value_levels F q₂ hk₂' hk₂)).trans ?_
    exact congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : C, (sHom X Y).obj d))
      (F.splitValue_comp q₁ q₂ hk₁ hk₂ _).symm

/-- The value on the levels commutes with the simplicial operators. -/
theorem faceValue_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (hq' : (cubeFace n).app d' ((Chains _ _).map θ q) ∈ (levelCorner n).obj d') :
    faceValue F ((Chains _ _).map θ q) hq' = (sHom _ _).map θ (faceValue F q hq) :=
  F.splitValue_map θ q _ _

/-- A known chain of levels continues into the corner. -/
theorem cubeFace_mem_of_isKnown
    {q : (Chains (⟨0⟩ : Level.{v} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d}
    (h : Family.IsKnown (joinFaces Q n) (starChain Q n) q) :
    (cubeFace n).app d q ∈ (levelCorner n).obj d := by
  obtain ⟨f, hf, hf'⟩ := Chains.exists_retraction q
  obtain ⟨c, hc⟩ : ∃ c, c ∉ Chains.support q := by
    obtain ⟨⟨a, ha⟩, -⟩ := h _ f hf
    exact ⟨⟨a⟩, fun hs => ha a (Prod.ext rfl (congrArg ULift.down (hf' _ hs)))⟩
  exact mem_levelCorner_of_notMem ((notMem_support_cubeFace_iff q).2 hc)

/-- At known vertices the value on the levels is the value. -/
theorem faceValue_of_isKnown (h : Family.IsKnown (joinFaces Q n) (starChain Q n) q) :
    faceValue F q hq = F.value (starChain Q n) q h :=
  F.splitValue_of_known q h _

/-- Through an inner level the value on the levels is the composite of the values. -/
theorem faceValue_comp {e : Level.{v} (n + 1)} (q₁ : (Chains (⟨0⟩ : Level.{v} (n + 1)) e).obj d)
    (q₂ : (Chains e ⟨Fin.last (n + 1)⟩).obj d)
    (h₁ : Family.IsKnown (joinFaces Q n) (starChain Q n) q₁)
    (h₂ : Family.IsKnown (joinFaces Q n) (starChain Q n) q₂)
    (hq : (cubeFace n).app d (Chains.comp q₁ q₂) ∈ (levelCorner n).obj d) :
    faceValue F (Chains.comp q₁ q₂) hq = sComp (F.value _ q₁ h₁) (F.value _ q₂ h₂) :=
  F.splitValue_comp q₁ q₂ h₁ h₂ _

/-- A chain of levels through an inner level continues into the corner. -/
theorem cubeFace_comp_mem {e : Level.{v} (n + 1)} (he : e ≠ ⟨0⟩)
    (he' : e ≠ ⟨Fin.last (n + 1)⟩) (q₁ : (Chains (⟨0⟩ : Level.{v} (n + 1)) e).obj d)
    (q₂ : (Chains e ⟨Fin.last (n + 1)⟩).obj d) :
    (cubeFace n).app d (Chains.comp q₁ q₂) ∈ (levelCorner n).obj d := by
  change Chains.comp (Chains.push (cubeVertex n) (Chains.comp q₁ q₂)) _ ∈ _
  rw [Chains.push_comp, Chains.comp_assoc]
  exact comp_mem_levelCorner he he' q₁ _

end Family

end InfinityCat.ConeCylinder
